#!/bin/bash
# SPDX-License-Identifier: Apache-2.0
# 
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
# http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

set -e

show_help() {
    cat << EOF
Usage: $(basename "$0") [CALIPTRA_SS_ROOT]

Verify that regression YAML files are in sync with the generation script.

This script:
  1. Copies regression YAMLs and master CSVs from src/*/stimulus
  2. Runs gen_caliptra_ss_regression_ymls.py on temporary copies
  3. Compares the generated files with the originals
  4. Fails if any differences are found

Arguments:
  CALIPTRA_SS_ROOT    Path to the Caliptra SS root directory (optional)
                      If not provided, uses \$CALIPTRA_SS_ROOT environment variable
                      or \$GITHUB_WORKSPACE in CI environment

Options:
  -h, --help          Show this help message and exit

Examples:
  # Run from anywhere with explicit path
  $(basename "$0") /path/to/caliptra-ss

  # Run with CALIPTRA_SS_ROOT environment variable set
  export CALIPTRA_SS_ROOT=/path/to/caliptra-ss
  $(basename "$0")

  # Run from within the repository (auto-detect)
  cd /path/to/caliptra-ss
  $(basename "$0")

Exit codes:
  0    Success - YAML files are in sync
  1    Failure - YAML files differ from generated output

EOF
}

# Parse command line arguments
if [ $# -ge 1 ] && { [ "$1" = "-h" ] || [ "$1" = "--help" ]; }; then
    show_help
    exit 0
fi

# Determine CALIPTRA_SS_ROOT
if [ $# -ge 1 ] && [ "$1" != "-h" ] && [ "$1" != "--help" ]; then
    CALIPTRA_SS_ROOT="$1"
elif [ -n "${CALIPTRA_SS_ROOT:-}" ]; then
    CALIPTRA_SS_ROOT="$CALIPTRA_SS_ROOT"
elif [ -n "${GITHUB_WORKSPACE:-}" ]; then
    CALIPTRA_SS_ROOT="$GITHUB_WORKSPACE"
else
    echo "Error: CALIPTRA_SS_ROOT not specified and not set as environment variable" >&2
    show_help
    exit 1
fi

# Validate CALIPTRA_SS_ROOT exists
if [ ! -d "$CALIPTRA_SS_ROOT" ]; then
    echo "Error: Directory does not exist: $CALIPTRA_SS_ROOT" >&2
    exit 1
fi

CALIPTRA_SS_ROOT=$(cd "$CALIPTRA_SS_ROOT" && pwd)
GEN_SCRIPT="$CALIPTRA_SS_ROOT/tools/scripts/gen_caliptra_ss_regression_ymls.py"

# Validate required paths exist
shopt -s nullglob
MASTER_CSVS=("$CALIPTRA_SS_ROOT"/src/*/stimulus/testsuites/*.csv)
if [ ${#MASTER_CSVS[@]} -eq 0 ]; then
    echo "Error: No master test CSVs found under src/*/stimulus/testsuites" >&2
    exit 1
fi

STIMULUS_DIRS=()
for testsuite_dir in "$CALIPTRA_SS_ROOT"/src/*/stimulus/testsuites; do
    csv_files=("$testsuite_dir"/*.csv)
    if [ ${#csv_files[@]} -gt 0 ]; then
        STIMULUS_DIRS+=("$(dirname "$testsuite_dir")")
    fi
done

if [ ! -f "$GEN_SCRIPT" ]; then
    echo "Error: Generation script not found: $GEN_SCRIPT" >&2
    exit 1
fi

# Colors for output
RED='\033[0;31m'
GREEN='\033[0;32m'
YELLOW='\033[1;33m'
NC='\033[0m' # No Color

echo "=================================================="
echo "Regression YAML Verification"
echo "=================================================="
echo "CALIPTRA_SS_ROOT: $CALIPTRA_SS_ROOT"
printf 'Stimulus Dir:     %s\n' "${STIMULUS_DIRS[@]}"
echo "Generation Script: $GEN_SCRIPT"
echo ""

# Create a temporary directory
TEMP_DIR=$(mktemp -d)
trap 'rm -rf -- "$TEMP_DIR"' EXIT

# Copy current YAML files to temp directory for comparison
echo "Copying current YAML and CSV files..."
for stimulus_dir in "${STIMULUS_DIRS[@]}"; do
    relative_dir="${stimulus_dir#"$CALIPTRA_SS_ROOT"/}"
    mkdir -p "$TEMP_DIR/$relative_dir/testsuites"
    cp "$stimulus_dir"/testsuites/*.csv "$TEMP_DIR/$relative_dir/testsuites/"
    yaml_files=("$stimulus_dir"/*.yml)
    if [ ${#yaml_files[@]} -gt 0 ]; then
        cp "${yaml_files[@]}" "$TEMP_DIR/$relative_dir/"
    fi
done

# Run the generation script
echo "Running generation script..."
if ! (
    cd "$TEMP_DIR"
    export CALIPTRA_SS_ROOT="$TEMP_DIR"
    python3 "$GEN_SCRIPT"
); then
    echo -e "${RED}ERROR: Generation script failed${NC}"
    exit 1
fi

echo ""

# Compare files
echo "Checking for changes in YAML files..."
echo "--------------------------------------------------"
DIFF_FOUND=0

for stimulus_dir in "${STIMULUS_DIRS[@]}"; do
    relative_dir="${stimulus_dir#"$CALIPTRA_SS_ROOT"/}"
    generated_dir="$TEMP_DIR/$relative_dir"
    for current_file in "$stimulus_dir"/*.yml; do
        filename=$(basename "$current_file")
        generated_file="$generated_dir/$filename"

        if [ ! -f "$generated_file" ]; then
            echo -e "${RED}ERROR: File removed: $relative_dir/$filename${NC}"
            DIFF_FOUND=1
            continue
        fi

        if ! diff -q "$current_file" "$generated_file" > /dev/null; then
            echo -e "${RED}ERROR: File modified: $relative_dir/$filename${NC}"
            echo "  Differences:"
            diff -u "$current_file" "$generated_file" | head -20
            echo ""
            DIFF_FOUND=1
        else
            echo -e "${GREEN}OK: No changes: $relative_dir/$filename${NC}"
        fi
    done

    # Check for newly created files
    for generated_file in "$generated_dir"/*.yml; do
        filename=$(basename "$generated_file")
        if [ ! -f "$stimulus_dir/$filename" ]; then
            echo -e "${RED}ERROR: New file created: $relative_dir/$filename${NC}"
            DIFF_FOUND=1
        fi
    done
done

echo "=================================================="
if [ $DIFF_FOUND -eq 0 ]; then
    echo -e "${GREEN}SUCCESS: All regression YAML files are up-to-date!${NC}"
    exit 0
else
    echo -e "${RED}FAILURE: Regression YAML files are NOT in sync${NC}"
    echo ""
    echo "To fix this issue:"
    echo "  1. Review the changes above"
    echo "  2. Add/remove the appropriate tests in the CSV file:"
    printf '     %s\n' "${MASTER_CSVS[@]}"
    echo "  3. Run the generation script to update YAML files:"
    echo "     python3 $GEN_SCRIPT"
    echo "  4. Commit both the updated CSV and YAML files"
    exit 1
fi

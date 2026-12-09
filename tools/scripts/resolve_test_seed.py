#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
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

import argparse
import os
from pathlib import Path
import re
import sys

import yaml


def load_mapping(path):
    with path.open(encoding="utf-8") as stream:
        document = yaml.safe_load(stream)
    if not isinstance(document, dict):
        raise ValueError("{} must contain a YAML mapping".format(path))
    return document


def resolve_seed(seed_override):
    if seed_override is not None:
        return seed_override
    config_path = Path("sim_config.yml")
    if config_path.exists() or config_path.is_symlink():
        config = load_mapping(config_path)
        for section in ("other", "files"):
            if not isinstance(config.get(section, {}), dict):
                raise ValueError("{}: {} must be a mapping".format(config_path, section))
        other = config.get("other", {})
        if "sim_seed" in other:
            return other["sim_seed"]
        test_file = config.get("files", {}).get("test-file")
        if test_file in (None, ""):
            return 1
        if not isinstance(test_file, str):
            raise ValueError("{}: files.test-file must be a path".format(config_path))
        test_path = Path(Path(os.path.expandvars(test_file)).name)
        return load_mapping(test_path).get("seed", 1)
    return os.environ.get("PLAYBOOK_RANDOM_SEED", "1")


def main():
    parser = argparse.ArgumentParser(description="Resolve the firmware seed for a simulation run.")
    parser.add_argument("--seed", help="Explicit seed override.")
    args = parser.parse_args()
    try:
        seed = os.path.expandvars(str(resolve_seed(args.seed)))
        if re.fullmatch(r"[0-9]+", seed) is None:
            raise ValueError("seed must be a non-negative integer, got {!r}".format(seed))
        print(int(seed))
    except (OSError, ValueError, yaml.YAMLError) as error:
        print("Unable to resolve simulation test seed: {}".format(error), file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())

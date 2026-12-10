# SPDX-License-Identifier: Apache-2.0
# 
# # Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
# # http://www.apache.org/licenses/LICENSE-2.0 
# # Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.
# **aha_poc** #

## **Overview** ##

Internal hands-on README describing use of Microsoft Playbook to build Caliptra project.
External integrators: review README.md at Repository root.

## Tracked work markers

`find_fixmes.py` requires PyYAML and scans the working-tree text of Git-tracked files, including
initialized nested submodules. There is no extension filter. It reports one row
per marker with its path, line, byte column, spelling, Git line author, matching
waiver file and entry line (or `-`), and the exact source line. Waived rows also
show the waiver's `comment` and `ok_for_release` number. Uncommitted lines are
labeled `UNCOMMITTED`. Use full Git history for accurate authors in CI.
Stdout groups findings under `UNWAIVED`, `WAIVED`, and `UNUSED WAIVERS`, in that
order. Empty sections show `None.`. `TOTALS` follows, then report paths (if
requested) and the exit code. The main report uses the same layout.

```sh
./tools/scripts/find_fixmes.py --release 2.1 --exclude .github --exclude tools/scripts/find_fixmes.py --exclude-regex '(?i)(?:^|/)README(?:\.[^/]+)?\Z' --exclude third_party/usb2/submodules/caliptra-rtl --exclude third_party/i3c-core/third_party/caliptra-rtl
./tools/scripts/find_fixmes.py --release 2.1 -d src/integration/ --exclude-regex '(?i)(?:^|/)README(?:\.[^/]+)?\Z'
./tools/scripts/find_fixmes.py --release 2.1 -d src/integration/ -r --exclude-regex '(?i)(?:^|/)README(?:\.[^/]+)?\Z'
./tools/scripts/find_fixmes.py --release 2.1 -d src/integration/ -r findings.txt --exclude-regex '(?i)(?:^|/)README(?:\.[^/]+)?\Z'
```

The first command mirrors CI: it skips the root `.github` directory, the scanner
script, all README files, and the Caliptra RTL copies nested in USB2 and I3C. It still
scans `third_party/caliptra-rtl`.

`--release MAJOR.MINOR` is required. Update this value in `.github/workflows/pre-run-check.yml`
for each new release. `-d DIR` scans only `DIR` and its descendants. A subdirectory run prints a
warning and checks only waivers whose repo-relative filenames are under that
directory, including unused and expired entries. Paths and waivers for
nested submodules use the same superproject root as a full scan. Without `-d`,
the entire current repository is scanned.

`-r` saves all reports together in a new `fixme_report_YYYYMMDD_HHMMSS/`
directory, using local time: `fixme_report.txt`
contains all findings, waiver diagnostics and the scan exit code; `unwaived.txt`
contains only unwaived findings; `owner-*.txt` has separate unwaived and waived
sections for each owner. If a directory for the same second already exists,
the next run appends `_1`, `_2`, etc. and leaves earlier reports untouched.
Pass an existing directory to `-r` to create the timestamped directory there,
or pass a filename such as `-r findings.txt` to name the main report inside it.
The scanner prints the absolute report directory and main report path immediately
before the exit code, including when findings cause a policy failure.
Without `-r`, the scanner writes no reports.

Add `--summary` to any scan command to show an aligned table of waived,
unwaived, and total marker occurrences per effective owner. The table omits
email addresses, groups confirmed aliases as in the detailed reports, and
keeps distinct owners with the same display name on separate rows. Expired waivers count as
unwaived; unused waivers are not findings and do not count toward owner totals.
The usual exit codes still apply. Combine `--summary` with `-r` to save only
the summary report, without the detail files.

The original Git author stays on every row. Owner reports group confirmed aliases
using `OWNER_ALIASES` in `tools/scripts/find_fixmes.py`; add an entry only after
the identities have been confirmed. Different emails are not merged on name
similarity alone. By default, uncommitted lines have their own `UNCOMMITTED` report.

To reassign all findings from one author, add a mapping to `OWNER_OVERRIDES`
in the script, for example `"Nilesh Patel": "Clayton Kuchta"`. The source is
the exact canonical Git contact (`Name <email>`) or display name; the contact
wins if both are configured. To reassign just one marker in the source, append
`:owner=someone:` immediately after the marker, before its description.
The effective owner is the matching waiver's `owner` if set, then the inline
owner, then a configured blanket override, and finally the Git line author.
Use a unique confirmed owner's display name or a full Git contact to route
findings to that person's report; other labels create their own owner report.
Reassigned rows show `owner` and `git_author`. Adding an inline directive changes
the exact source text, so any waiver for the old line must be updated.
Changing a waiver's `owner` reassigns the finding without editing the source.

Each `--exclude` is a literal repo-relative path, not a glob.
Each `--exclude-regex` searches the full repo-relative file path, including its
submodule prefix, using a Python regular expression. Both options are repeatable.
Only `--exclude` can skip an uninitialized submodule. Binary files, symlinks,
untracked files and the active waiver file
are not scanned. Matching is case-insensitive and includes plurals, adjacent
transpositions, doubled letters, zero-for-O substitutions and hyphen/underscore
forms. It is not a general spellchecker.

To waive a finding, add a list entry to `.github/workflow_metadata/fixme_waivers.yml`
(or `--waivers PATH`). Copy the quoted `filename` and `text` values from the report,
explain the waiver in `comment`, and set the release number in `ok_for_release`:

```yaml
- filename: "src/example.c"
  text: "\treturn 0; // TODO: handle timeout  "
  comment: "Timeout handling is deferred until the register map is reviewed."
  ok_for_release: 2.1
  owner: "Firmware team"
```

`filename`, `text`, `comment`, and `ok_for_release` are required. `owner` is optional:
use a nonempty string to assign all markers on the matched line to that person or team.
It also appears as `waiver_owner` in reports. The assignment still applies if
the waiver has expired; it does not make the finding waived. When multiple waivers match the same
filename and exact text, the scanner prefers one labeled with the Git author
or their confirmed alias. Otherwise it uses the first matching entry. This lets
each owner have one section without changing which lines qualify for a waiver.
A waiver applies only if `ok_for_release` is at least the requested release.
Major and minor components are compared as integers, so `2.10` comes after `2.2`.
When a waiver expires, resolve the finding and remove the waiver, or review it
and update `ok_for_release` to the new release number.
Here `\t` means one tab, and the two
spaces before the closing quote are part of the match. Code, comments, case
and all whitespace must match; only the line ending is ignored. The line can
move anywhere within the same file. One waiver covers all markers on one
occurrence of that line; repeat the entry to waive a second identical line.

The scanner exits **1** if a finding is unwaived or any loaded waiver is unused
or older than the requested release. Findings with expired waivers are unwaived.
This includes extra duplicate entries and waivers inside the scan directory
whose paths are skipped with `--exclude` or `--exclude-regex`.
Policy failures appear in stdout and in the optional report. A clean run exits
**0**. Malformed waivers (including a missing or blank `comment` or a missing
or invalid `ok_for_release`), input errors, and Git errors exit **2**.
The last line prints the exit code and `PASS` or `FAIL`. On failure it
lists every failed policy with its count, or gives the specific error. The
same line ends the saved report when it can be written.

## UVM RAL generation

`gen_ral.py` generates interface-local UVM packages or include files, plus a
SystemVerilog base-address configuration package, from schema-version-2 YAML
recipes. For example, from the repository root:

```sh
python3 tools/scripts/gen_ral.py -h
python3 tools/scripts/gen_ral.py --recipe src/usb/rdl/ral_exports.yml
python3 tools/scripts/gen_ral.py --recipe src/usb/rdl/ral_exports.yml --check
```

`-h`/`--help` is a self-contained reference for all recipe fields, types,
defaults, path rules, generated outputs, base-address handling, and exit codes.
It includes complete, runnable RDL and YAML examples.

Each interface directly names the RDL component to configure. For example:

```yaml
schema_version: 2
config_output: generated/example_config_pkg.sv
interfaces:
  - name: packet
    rdl:
      file: packet_memory.rdl
      definition: packet_memory
      parameters:
        ROWS: 512
      include_paths: []
      defines: {}
    base_address: 0x1000
    output:
      path: generated/packet_ral_pkg.sv
      class_name: packet_ral
      memory_instance: storage
```

The `--recipe` path is relative to the invocation directory. All paths inside
the YAML are relative to the recipe directory; absolute paths are accepted,
but YAML paths do not expand `~` or environment variables.
`rdl.file` is one entry file; its includes provide dependencies.
`rdl.definition` must name an address map or memory. `rdl.parameters` is a
required mapping, possibly empty, of scalar unsigned 64-bit integer, boolean, or string
overrides. Values are passed to the RDL compiler, not evaluated as Python or
interpolated as RDL expressions. Optional `rdl.defines` is a mapping of
preprocessor values; `rdl.include_paths` is an ordered list of search directories.

The example requires a local `packet_memory` definition with a `ROWS`
parameter. For a standalone memory, the generator creates and cleans up a
temporary RDL wrapper, forwarding parameters into an external memory at
offset zero before elaboration. The example produces
`packet_ral.storage.m_mem`, preserving memory width, depth, access properties,
and virtual registers. The optional `memory_instance` defaults to `memory`
and is invalid for an address-map input.

`output.class_name` is required. `output.format` defaults to `package`
(`.sv`); `include` requires `.svh`. Package names come from file stems.
`reuse_class_definitions` and `use_uvm_factory` both default to `false`.
Class reuse may change names according to the RDL types; combinations that
cannot honor the requested top `class_name` fail explicitly.

`base_address` is a required unsigned 64-bit byte address. The complete RDL
aperture must fit that range. `config_output` emits
`<UPPERCASE_INTERFACE_NAME>_BASE_ADDRESS` constants, such as
`PACKET_BASE_ADDRESS`, as 64-bit values. Generated RAL children remain
zero-based: the consuming testbench must apply each constant exactly once
at its corresponding root map and check it fits the physical bus. The USB TB
does this in `usb_reg_model.svh`. Equal bases on separate interfaces are legal.
The recipe configures RAL, not DUT parameters or bus translation.

Duplicate YAML keys, interface names/base symbols, package/top-class names or include guards,
invalid identifiers/options, and conflicting output/input paths are errors.
Each interface generates its own model even when RDL inputs are shared.
All outputs are rendered before writing; unchanged outputs are not rewritten.
`--check` reports missing or stale models and configuration without writing
outputs. No register RTL, software headers, documentation, or manifests are
generated.


## **Workspace Setup** ##

### 1. Create a workspace as shown [here](https://dev.azure.com/ms-tsd/Documents/_wiki/wikis/Documents.wiki/114/Workspace-Commands).

Preferred command for making a workspace with this repo,

`make-workspace --project AHA_POC --top <Please_Add_TOP_NAME_Here> --directory integration_lib`


or,


`make-workspace --url git@ssh.dev.azure.com:v3/ms-tsd/AHA_POC/Caliptra --directory integration_lib`

### 2. Add comodules and then, recursively pull all comodules into the workspace (as per the tags specified in .git-comodules).

`pb workspace update`

<br>

# **Build Command:** #

`pb fe build --tb <top_from_compilespecs>::<compile_unit_name>_tb`


or,


`pb fe build --tb integration_lib::integration_tb`


or,


`pb fe build --tb integration_lib::integration_top`


or with IUS,


`pb fe build --tb integration_lib::integration_top --tool ius --targets packages rtl elab --options rtl="+define+TSD_DISABLE_ASSERTIONS"`


<br>

# **Lint Command:** #


`pb fe lint rtl --tb <top_from_compilespecs>::<compile_unit_name>_tb`


or,


`pb fe lint rtl --tb integration_lib::integration_top`


<br>

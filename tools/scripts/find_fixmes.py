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

"""Report tracked work markers, their line authors, and any matching waivers."""

import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from datetime import datetime
import hashlib
from itertools import count
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from typing import NamedTuple

import yaml


WAIVERS = ".github/workflow_metadata/fixme_waivers.yml"
DEFAULT_REPORT = "fixme_report.txt"
# Confirmed aliases, keyed by the case-folded Git name and email together.
OWNER_ALIASES = {
    "anjana parthasarathy <107714838+anjpar@users.noreply.github.com>": "Anjana Parthasarathy <anjpar@microsoft.com>",
    "caleb <11879229+calebofearth@users.noreply.github.com>": "Caleb Whitehead <cwhitehead@microsoft.com>",
    "clayton8 <ckuchta@microsoft.com>": "Clayton Kuchta <ckuchta@microsoft.com>",
    "clayton8 <clayton.kuchta@gmail.com>": "Clayton Kuchta <ckuchta@microsoft.com>",
    "emre karabulut <63821295+ekarabu@users.noreply.github.com>": "Emre Karabulut <ekarabulut@microsoft.com>",
    "upadhyayulakiran <125604693+upadhyayulakiran@users.noreply.github.com>": "Kiran Upadhyayula <kupadhyayula@microsoft.com>",
    "michael norris <108370498+nitsirks@users.noreply.github.com>": "Michael Norris <michnorris@microsoft.com>",
    "michael norris <michnorris@fe719.svceng.com>": "Michael Norris <michnorris@microsoft.com>",
    "mojtaba bisheh-niasar <102058313+mojtaba-bisheh@users.noreply.github.com>": "Mojtaba Bisheh Niasar <mojtabab@microsoft.com>",
    "mojtaba bisheh niasar <mojtabab@fe718.svceng.com>": "Mojtaba Bisheh Niasar <mojtabab@microsoft.com>",
    "nilesh patel <142342517+nileshbpat@users.noreply.github.com>": "Nilesh Patel <pateln@microsoft.com>",
}
# Blanket reassignments, keyed by canonical Git contact or exact display name.
OWNER_OVERRIDES = {
    # "Nilesh Patel": "Clayton Kuchta",
}
# Keep the expression compatible with both Git's extended regex and Python.
MARKER_NAMES = ("FIXME", "TODO")
WORDS = {*MARKER_NAMES, "TO-DO", "TO_DO", "FIX-ME", "FIX_ME", "T0DO", "TOD0", "T0D0"}
for word in MARKER_NAMES:
    WORDS.update(word[:i] + word[i + 1] + word[i] + word[i + 2:] for i in range(len(word) - 1))
    WORDS.update(word[:i] + word[i] + word[i:] for i in range(len(word)))
PATTERN = "(" + "|".join(sorted(WORDS)) + ")s?"
MARKER = re.compile(rb"\b(?P<token>" + PATTERN.encode() + rb")\b(?::owner=(?P<owner>[^:\x00-\x1f]+):)?", re.IGNORECASE)


def run_git(repo, *args, allowed=(0,)):
    result = subprocess.run(["git", "-C", repo, *args], stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            env={**os.environ, "LC_ALL": "C"})
    if result.returncode not in allowed:
        raise ValueError(f"{repo}: {result.stderr.decode(errors='replace').strip() or 'git ' + args[0] + ' failed'}")
    return result.stdout


def repo_path(value):
    path = Path(value)
    if path.is_absolute() or ".." in path.parts or path == Path("."):
        raise ValueError(f"expected a repository-relative file or directory, got {value!r}")
    return path


def path_regex(value):
    try:
        return re.compile(value)
    except re.error as error:
        raise argparse.ArgumentTypeError(str(error)) from error


def quoted(value):
    return yaml.safe_dump(value, default_style='"', width=float("inf")).rstrip("\n")


class Release(NamedTuple):
    major: int
    minor: int

    def __str__(self):
        return f"{self.major}.{self.minor}"


def parse_release(value, field):
    match = re.fullmatch(r"(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)", value)
    if not match:
        raise ValueError(f"{field} must be a release number in MAJOR.MINOR format (e.g. 2.1)")
    return Release(int(match[1]), int(match[2]))


@dataclass
class Waiver:
    filename: Path
    text: bytes
    location: str
    comment: str
    ok_for_release: Release
    owner: str = ""
    used: bool = False

    def __str__(self):
        owner_field = f"\twaiver_owner={quoted(self.owner)}" if self.owner else ""
        return f"{self.location}\tcomment={quoted(self.comment)}\tok_for_release={self.ok_for_release}{owner_field}"


def load_waivers(path, root, scope):
    result = []
    display = path.relative_to(root) if root in path.parents else path
    with path.open(encoding="utf-8") as entries:
        # Keep each entry's source line so the report points to the applied waiver.
        loader = yaml.SafeLoader(entries)
        try:
            document = loader.get_single_node()
            if document is None:
                return result
            if not isinstance(document, yaml.SequenceNode) or document.tag != "tag:yaml.org,2002:seq":
                raise ValueError(f"{display}: expected a YAML list of waivers")
            for node in document.value:
                location = f"{display}:{node.start_mark.line + 1}"
                entry = loader.construct_object(node, deep=True)
                if not isinstance(entry, dict) or not isinstance(entry.get("filename"), str) or not entry["filename"].strip():
                    raise ValueError(f"{location}: expected a nonempty filename")
                filename = repo_path(entry["filename"])
                if scope not in filename.parents:
                    continue
                if set(entry) - {"owner"} != {"filename", "text", "comment", "ok_for_release"} or len(node.value) != len(entry):
                    raise ValueError(f"{location}: expected filename, text, comment, ok_for_release and optionally owner, with no duplicate fields")
                if not all(isinstance(entry[k], str) and entry[k].strip() for k in ("text", "comment")):
                    raise ValueError(f"{location}: text and comment must be nonempty strings")
                if "owner" in entry and not (isinstance(entry["owner"], str) and entry["owner"].strip()):
                    raise ValueError(f"{location}: owner must be a nonempty string when specified")
                # Use the scalar spelling to distinguish releases such as 2.10 and 2.1.
                release_node = next(value for key, value in node.value if key.value == "ok_for_release")
                release_text = release_node.value if isinstance(release_node, yaml.ScalarNode) else ""
                release = parse_release(release_text, f"{location}: ok_for_release")
                text = entry["text"].encode("utf-8", errors="surrogateescape")
                if b"\n" in text:
                    raise ValueError(f"{location}: text must contain one source line")
                result.append(Waiver(filename, text, location, entry["comment"], release, owner=entry.get("owner", "")))
        finally:
            loader.dispose()
    return result


def repositories(root, excluded, prefix, subtree=Path(".")):
    repo = root / prefix
    scope = prefix / subtree
    if scope in excluded or any(parent in excluded for parent in scope.parents):
        return
    exclusions = [":(top,exclude,literal)" + str(path.relative_to(prefix)) for path in sorted(excluded) if prefix in path.parents]
    include = "." if subtree == Path(".") else ":(top,literal)" + str(subtree)
    paths = ["--", include, *exclusions]
    yield repo, prefix, paths
    for record in run_git(repo, "ls-files", "--stage", "-z", *paths).split(b"\0"):
        if record.startswith(b"160000 "):
            sub = prefix / os.fsdecode(record.split(b"\t", 1)[1])
            if not (root / sub / ".git").exists():
                raise ValueError(f"{sub}: submodule not initialized; initialize it or use --exclude {sub}")
            yield from repositories(root, excluded, sub)


def matched_lines(repo, paths):
    data = run_git(repo, "grep", "--no-recurse-submodules", "--no-color", "--no-heading", "--no-break", "--no-column",
                   "-InHziwE", "-e", PATTERN, *paths, allowed=(0, 1))
    files = defaultdict(list)
    # With -z, the filename and line number end in NUL, even for filenames containing newlines.
    for match in re.finditer(rb"([^\0]+)\0(\d+)\0([^\n]*)\n", data):
        path, number, text = match.groups()
        files[os.fsdecode(path)].append((int(number), text.removesuffix(b"\r")))
    return files


def blame(repo, path, lines):
    args = []
    for number, _ in lines:
        args.extend(("-L", f"{number},{number}"))
    data = run_git(repo, "blame", "--line-porcelain", *args, "--", path)
    owners = {}
    for line in data.split(b"\n"):
        if re.fullmatch(rb"[0-9a-f]{40,64} \d+ \d+( \d+)?", line):
            sha, _, final, *_ = line.split()
            number = int(final)
        elif line.startswith(b"author "):
            author = line[7:].decode(errors="replace")
        elif line.startswith(b"author-mail "):
            email = line[12:].decode(errors="replace")
            owners[number] = "UNCOMMITTED" if not sha.strip(b"0") else f"{author} {email}"
    return owners


def canonical_owner(author):
    return OWNER_ALIASES.get(author.casefold(), author)


def finding_owner(author, inline_owner, waiver_owner=""):
    assigned = waiver_owner.strip() or (inline_owner.decode("utf-8", errors="replace").strip() if inline_owner else "")
    if not assigned:
        contact = canonical_owner(author)
        assigned = OWNER_OVERRIDES.get(contact) or OWNER_OVERRIDES.get(contact.rsplit(" <", 1)[0])
    if not assigned:
        return author
    contacts = {contact for contact in OWNER_ALIASES.values() if contact.rsplit(" <", 1)[0] == assigned}
    return contacts.pop() if len(contacts) == 1 else canonical_owner(assigned)


def scan(repos, waivers, release, exclude_regexes=()):
    remaining = defaultdict(list)
    for waiver in waivers:
        remaining[waiver.filename, waiver.text].append(waiver)

    with ThreadPoolExecutor(max_workers=4) as workers:
        for repo, prefix, paths in repos:
            files = matched_lines(repo, paths)
            if exclude_regexes:
                files = {
                    path: lines for path, lines in files.items()
                    if not any(pattern.search((prefix / path).as_posix()) for pattern in exclude_regexes)
                }
            if not files:
                continue
            has_head = bool(run_git(repo, "rev-parse", "--verify", "-q", "HEAD", allowed=(0, 1)))
            owners_by_file = workers.map(lambda path: blame(repo, path, files[path]) if has_head else {}, files)
            for path, owners in zip(files, owners_by_file):
                relative = prefix / path
                for number, text in files[path]:
                    author = owners[number] if has_head else "UNCOMMITTED"
                    entries = remaining.get((relative, text))
                    waiver = None
                    if entries:
                        index = 0
                        if len(entries) > 1:
                            canonical = canonical_owner(author)
                            labels = {author, canonical, author.rsplit(" <", 1)[0], canonical.rsplit(" <", 1)[0]}
                            index = next((i for i, entry in enumerate(entries) if entry.owner in labels), 0)
                        waiver = entries.pop(index)
                    is_waived = waiver is not None and waiver.ok_for_release >= release
                    status = "WAIVED" if is_waived else "UNWAIVED"
                    waiver_status = "\twaiver_status=EXPIRED" if waiver and not is_waived else ""
                    source = quoted(text.decode("utf-8", errors="surrogateescape"))
                    fields = f"filename={quoted(str(relative))} text={source}"
                    for marker in MARKER.finditer(text):
                        if waiver:
                            waiver.used = True
                        owner = finding_owner(author, marker["owner"], waiver.owner if waiver else "")
                        provenance = f"\tgit_author={author}" if owner != author else ""
                        row = (f"{status}\t{relative}:{number}:{marker.start() + 1}\tmarker={marker['token'].decode()}\towner={owner}{provenance}"
                               f"\twaiver={waiver or '-'}{waiver_status}\t{fields}")
                        yield owner, is_waived, row


def create_report_path(requested, root):
    base = requested / DEFAULT_REPORT if requested.is_dir() else requested
    parent = base.parent.resolve()
    if ".git" in parent.parts or not parent.is_dir():
        raise ValueError(f"invalid report parent directory: {parent}")
    if base.name == "unwaived.txt" or re.fullmatch(r"owner-[a-z0-9-]+-[0-9a-f]{16}\.txt", base.name):
        raise ValueError(f"invalid main report name: {requested}")
    stamp = datetime.now().strftime("fixme_report_%Y%m%d_%H%M%S")
    for i in count():
        directory = parent / (stamp if i == 0 else f"{stamp}_{i}")
        if root in directory.parents and run_git(parent, "--literal-pathspecs", "ls-files", "-z", "--", directory.name):
            continue
        try:
            directory.mkdir()
        except FileExistsError:
            continue
        return directory / base.name


def write_detail_reports(directory, findings, warning):
    groups = defaultdict(list)
    unwaived = []
    for owner, is_waived, row in findings:
        groups[canonical_owner(owner)].append((is_waived, row))
        if not is_waived:
            unwaived.append(row)

    header = "FIXME scanner report: "
    prefix = [warning] if warning else []
    outputs = {"unwaived.txt": [header + "Unwaived findings", *prefix, *unwaived, f"Unwaived: {len(unwaived)}"]}
    for owner, rows in groups.items():
        name = owner.rsplit(" <", 1)[0]
        slug = re.sub(r"[^a-z0-9]+", "-", name.lower()).strip("-")[:80] or "owner"
        # Display names are not unique; keep filenames stable even when scanning a subtree.
        suffix = hashlib.sha256(owner.encode()).hexdigest()[:16]
        waived_rows = [row for is_waived, row in rows if is_waived]
        open_rows = [row for is_waived, row in rows if not is_waived]
        outputs[f"owner-{slug}-{suffix}.txt"] = [
            header + owner, *prefix, f"Unwaived: {len(open_rows)}", *open_rows,
            f"Waived: {len(waived_rows)}", *waived_rows, f"Total: {len(rows)}",
        ]

    with TemporaryDirectory(dir=directory) as work:
        for name, lines in outputs.items():
            (Path(work) / name).write_text("\n".join(lines) + "\n", encoding="utf-8")
        for name in outputs:
            (Path(work) / name).replace(directory / name)


def exit_message(code, reason=""):
    if code == 0:
        return "Exit code: 0 (PASS)"
    return f"Exit code: {code} (FAIL) - {' '.join(reason.splitlines())}"


class ScanArgumentParser(argparse.ArgumentParser):
    def exit(self, status=0, message=None):
        print(exit_message(status, (message or "").strip()), file=sys.stderr if status else sys.stdout)
        super().exit(status)


def main():
    examples = " or ".join(f"{name}:owner=someone:" for name in MARKER_NAMES)
    parser = ScanArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter, epilog=(
        "Owner overrides:\n"
        "  Waiver: a matching entry's owner field takes precedence over every other assignment.\n"
        f"  Inline: {examples} assigns just that marker to someone.\n"
        "  Blanket: add an entry to OWNER_OVERRIDES in tools/scripts/find_fixmes.py,\n"
        '  e.g. "Nilesh Patel": "Clayton Kuchta", to reassign all of that author\'s findings.\n'
        "  An inline owner takes precedence over a blanket override; otherwise use the Git line author.\n\n"
        "Exit codes: 0 clean, 1 unwaived finding or waiver policy failure, 2 invalid input or Git error."
    ))
    parser.add_argument("-d", "--directory", type=Path, help="scan only this directory and its descendants (default: entire current repository)")
    parser.add_argument("-r", "--report", nargs="?", const=DEFAULT_REPORT, type=Path, help="save all reports in fixme_report_YYYYMMDD_HHMMSS/; optionally specify a parent directory or main report path", metavar="PATH")
    parser.add_argument("--summary", action="store_true", help="show only waived, unwaived, and total marker counts per owner")
    parser.add_argument("--exclude", action="append", default=[], metavar="PATH", help="skip an exact repo-relative file or directory, including its descendants (repeatable)")
    parser.add_argument("--exclude-regex", action="append", default=[], type=path_regex, metavar="REGEX", help="skip files whose repo-relative path matches a Python regex search (repeatable)")
    parser.add_argument("--waivers", type=Path, help=f"YAML exact-line waiver file (default: repo's {WAIVERS} if present)")
    parser.add_argument("--release", required=True, metavar="MAJOR.MINOR", help="minimum release number a waiver must be approved for (e.g. 2.1)")
    args = parser.parse_args()
    report = None
    report_lines = []
    reasons = []

    def emit(row=""):
        print(row)
        if report:
            report_lines.append(row)

    try:
        release = parse_release(args.release, "--release")
        repo = Path(os.fsdecode(run_git(args.directory or Path.cwd(), "rev-parse", "--show-toplevel").removesuffix(b"\n")))
        root = repo
        directory = repo
        if args.directory is not None:
            directory = args.directory.resolve()
            # Submodule scans must use the same waiver file and filenames as a scan of the superproject.
            while parent := run_git(root, "rev-parse", "--show-superproject-working-tree").removesuffix(b"\n"):
                root = Path(os.fsdecode(parent))
        scope = directory.relative_to(root)
        waiver_path = (args.waivers or root / WAIVERS).resolve()
        if args.report:
            report = create_report_path(args.report, root)
        excluded = {repo_path(value) for value in args.exclude}
        if root in waiver_path.parents:
            excluded.add(waiver_path.relative_to(root))
        warning = ""
        if scope != Path("."):
            warning = f"WARNING: Scanning only {scope}/. Only waivers in this subdirectory are checked for unused entries."
            emit(warning)
            emit()
        waivers = load_waivers(waiver_path, root, scope) if args.waivers or waiver_path.exists() else []
        repos = repositories(root, excluded, repo.relative_to(root), directory.relative_to(repo))
        findings = []
        owner_counts = defaultdict(Counter)
        waived = 0
        unwaived = 0
        waived_rows = []
        if not args.summary:
            emit("--- UNWAIVED ---")
        for owner, is_waived, row in scan(repos, waivers, release, args.exclude_regex):
            if is_waived:
                waived += 1
            else:
                unwaived += 1
            if args.summary:
                owner_counts[canonical_owner(owner)][is_waived] += 1
            else:
                if is_waived:
                    waived_rows.append(row)
                else:
                    emit(f"  {row}")
                if report:
                    findings.append((owner, is_waived, row))
        unused = [waiver for waiver in waivers if not waiver.used]
        expired = [waiver for waiver in waivers if waiver.ok_for_release < release]
        if args.summary:
            rows = [("Owner", "Waived", "Unwaived", "Total")]
            for owner, counts in sorted(owner_counts.items(), key=lambda item: (item[0].casefold(), item[0])):
                name = owner.rsplit(" <", 1)[0] if owner.endswith(">") else owner
                if not name or re.fullmatch(r"<?[^\s<>@]+@[^\s<>@]+>?", name):
                    name = "(email-only owner)"
                rows.append((name, str(counts[True]), str(counts[False]), str(counts[True] + counts[False])))
            name_width, waived_width, unwaived_width, total_width = (max(map(len, column)) for column in zip(*rows))
            for name, waived_count, unwaived_count, total in rows:
                emit(f"{name:<{name_width}}  {waived_count:>{waived_width}}  {unwaived_count:>{unwaived_width}}  {total:>{total_width}}")
        else:
            if not unwaived:
                emit("  None.")

            emit()
            emit("--- WAIVED ---")
            for row in waived_rows:
                emit(f"  {row}")
            if not waived_rows:
                emit("  None.")

            emit()
            emit("--- UNUSED WAIVERS ---")
            for waiver in unused:
                source = quoted(waiver.text.decode("utf-8", errors="surrogateescape"))
                emit(f"  UNUSED WAIVER\twaiver={waiver}\tfilename={quoted(str(waiver.filename))} text={source}")
            if not unused:
                emit("  None.")

            emit()
            emit("--- TOTALS ---")
            emit(f"  Total findings: {unwaived + waived}")
            emit(f"  Unwaived: {unwaived}")
            emit(f"  Waived: {waived}")
            emit(f"  Waivers checked: {len(waivers)}")
            emit(f"  Unused waivers: {len(unused)}")
            emit(f"  Waivers not approved for release {release}: {len(expired)}")
            for waiver in expired:
                emit(f"    NOT APPROVED FOR RELEASE {release}\twaiver={waiver}\tfilename={quoted(str(waiver.filename))}")
        if unwaived:
            reasons.append(f"unwaived findings: {unwaived}")
        if unused:
            reasons.append(f"unused waivers: {len(unused)}")
        if expired:
            reasons.append(f"waivers not approved for release {release}: {len(expired)}")
        code = int(bool(reasons))
        if report and not args.summary:
            write_detail_reports(report.parent, findings, warning)
    except (OSError, ValueError, yaml.YAMLError) as error:
        code = 2
        reasons.append(f"error: {error}")

    footer = exit_message(code, "; ".join(reasons))
    if report:
        emit()
        emit("Report files:")
        emit(f"  Report directory: {report.parent}")
        try:
            location = f"  Main report: {report}"
            report_lines.extend((location, "", footer))
            report.write_text("\n".join(report_lines) + "\n", encoding="utf-8")
        except (OSError, ValueError) as error:
            code = 2
            reasons.append(f"could not write report {report}: {error}")
            footer = exit_message(code, "; ".join(reasons))
        else:
            print(location)
    print()
    sys.stdout.flush()
    print(footer, file=sys.stderr if code == 2 else sys.stdout)
    return code


if __name__ == "__main__":
    sys.exit(main())

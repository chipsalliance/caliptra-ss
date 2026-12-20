#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
#
# Copyright 2026 Google LLC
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

"""Extract normalized IP regression & coverage metrics from VCS URG and DVSim.

Zero third-party dependencies (Python 3.9+ stdlib only).

Supports:
  - VCS URG text reports (`dashboard.txt`, `hierarchy.txt`, `groups.txt`,
    `asserts.txt`, `tests.txt`) produced by `urg -format both`.
  - Optional DVSim regression results (`results*.json`, `report.html`, or
    Markdown summary output) for authoritative pass/fail/total counts
    (important because VCS DVSim deletes failing test VDBs before URG merge).
  - Optional waiver file (`.el`) SHA-256 digest and git provenance capture.
"""

from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import re
import subprocess
import sys
from collections import defaultdict
from pathlib import Path
from typing import Any


SCHEMA_VERSION = 1

# URG `dashboard.txt` / `hierarchy.txt` numeric value or missing (`--`)
_NUM_OR_DASH = r"(?:\d+(?:\.\d+)?|--)"


def _parse_float(token: str) -> float | None:
    token = token.strip()
    if not token or token == "--" or token.upper() == "N/A":
        return None
    return round(float(token.rstrip("%")), 2)


def _mean(values: list[float | None]) -> float | None:
    present = [v for v in values if v is not None]
    if not present:
        return None
    return round(sum(present) / len(present), 2)


def _sha256_file(path: Path) -> str | None:
    if not path.is_file():
        return None
    digest = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            digest.update(chunk)
    return digest.hexdigest()


def _git_info(repo_dir: Path | None) -> tuple[str | None, str | None]:
    if not repo_dir or not repo_dir.exists():
        return None, None
    try:
        sha = subprocess.check_output(
            ["git", "-C", str(repo_dir), "rev-parse", "HEAD"],
            stderr=subprocess.DEVNULL,
            text=True,
        ).strip()
        branch = subprocess.check_output(
            ["git", "-C", str(repo_dir), "rev-parse", "--abbrev-ref", "HEAD"],
            stderr=subprocess.DEVNULL,
            text=True,
        ).strip()
        return sha, branch
    except (subprocess.SubprocessError, OSError):
        return None, None


def _parse_urg_date(raw: str) -> str | None:
    """Convert URG header date (e.g. 'Tue Nov 17 17:45:41 2026') to ISO-8601 UTC."""
    raw = raw.strip()
    for fmt in ("%a %b %d %H:%M:%S %Y", "%a %b %d %H:%M:%S %Z %Y"):
        try:
            parsed = dt.datetime.strptime(raw, fmt)
            return parsed.replace(tzinfo=dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
        except ValueError:
            continue
    return None


def parse_urg_dashboard(path: Path) -> dict[str, Any]:
    """Parse Synopsys URG `dashboard.txt`."""
    text = path.read_text(encoding="utf-8", errors="replace")
    lines = text.splitlines()

    meta: dict[str, Any] = {
        "date_raw": None,
        "timestamp_utc": None,
        "simulator": None,
        "urg_tests_count": None,
        "urg_score_pct": None,
        "line_pct": None,
        "cond_pct": None,
        "toggle_pct": None,
        "fsm_pct": None,
        "branch_pct": None,
        "assert_pct": None,
        "functional_pct": None,
        "functional_bins_covered": None,
        "functional_bins_total": None,
    }

    for i, line in enumerate(lines):
        s = line.strip()
        if s.startswith("Date:"):
            raw_date = s.split(":", 1)[1].strip()
            meta["date_raw"] = raw_date
            meta["timestamp_utc"] = _parse_urg_date(raw_date)
        elif s.startswith("Version:"):
            meta["simulator"] = f"VCS {s.split(':', 1)[1].strip()}"
        elif s.startswith("Number of tests:"):
            m = re.search(r"(\d+)", s)
            if m:
                meta["urg_tests_count"] = int(m.group(1))
        elif s == "Total Coverage Summary" and i + 2 < len(lines):
            headers = lines[i + 1].split()
            values = lines[i + 2].split()
            mapping = dict(zip(headers, values))
            meta["urg_score_pct"] = _parse_float(mapping.get("SCORE", ""))
            meta["line_pct"] = _parse_float(mapping.get("LINE", ""))
            meta["cond_pct"] = _parse_float(mapping.get("COND", ""))
            meta["toggle_pct"] = _parse_float(mapping.get("TOGGLE", ""))
            meta["fsm_pct"] = _parse_float(mapping.get("FSM", ""))
            meta["branch_pct"] = _parse_float(mapping.get("BRANCH", ""))
            meta["assert_pct"] = _parse_float(mapping.get("ASSERT", ""))
            meta["functional_pct"] = _parse_float(mapping.get("GROUP", ""))
        elif s == "Total Groups Coverage Summary" and i + 2 < len(lines):
            values = lines[i + 2].split()
            if len(values) >= 3 and values[0].isdigit() and values[1].isdigit():
                meta["functional_bins_covered"] = int(values[0])
                meta["functional_bins_total"] = int(values[1])
                if meta["functional_pct"] is None:
                    meta["functional_pct"] = _parse_float(values[2])

    return meta


def parse_urg_hierarchy(path: Path, max_depth: int = 2) -> list[dict[str, Any]]:
    """Parse top-level and immediate DUT submodule rows from URG `hierarchy.txt`."""
    if not path.is_file():
        return []

    lines = path.read_text(encoding="utf-8", errors="replace").splitlines()
    submodules: list[dict[str, Any]] = []
    dut_indent: int | None = None
    row_re = re.compile(
        rf"^(?P<indent>\s*)(?P<score>{_NUM_OR_DASH})\s+"
        rf"(?P<line>{_NUM_OR_DASH})\s+(?P<cond>{_NUM_OR_DASH})\s+"
        rf"(?P<toggle>{_NUM_OR_DASH})\s+(?P<fsm>{_NUM_OR_DASH})\s+"
        rf"(?P<branch>{_NUM_OR_DASH})\s+(?P<assert>{_NUM_OR_DASH})\s+"
        rf"(?P<name>\S+)\s*$"
    )

    for line in lines:
        m = row_re.match(line)
        if not m:
            continue
        indent = len(m.group("indent"))
        raw_name = re.sub(r"\([xX]\)$", "", m.group("name"))
        entry = {
            "name": raw_name,
            "indent": indent,
            "score_pct": _parse_float(m.group("score")),
            "line_pct": _parse_float(m.group("line")),
            "cond_pct": _parse_float(m.group("cond")),
            "toggle_pct": _parse_float(m.group("toggle")),
            "fsm_pct": _parse_float(m.group("fsm")),
            "branch_pct": _parse_float(m.group("branch")),
            "assert_pct": _parse_float(m.group("assert")),
        }

        if raw_name == "dut" and dut_indent is None:
            dut_indent = indent
            entry["depth"] = 0
            submodules.append(entry)
            continue

        if dut_indent is not None:
            if indent <= dut_indent:
                # Left the `dut` subtree
                break
            # URG indents each hierarchy level by 2 spaces
            depth = max(1, (indent - dut_indent + 1) // 2)
            if depth <= max_depth:
                entry["depth"] = depth
                submodules.append(entry)

    # Strip internal `indent` helper key
    for item in submodules:
        item.pop("indent", None)
    return submodules


def parse_urg_groups(path: Path) -> tuple[int, list[dict[str, Any]]]:
    """Parse individual SystemVerilog covergroups from URG `groups.txt`."""
    if not path.is_file():
        return 0, []

    lines = path.read_text(encoding="utf-8", errors="replace").splitlines()
    total_groups = 0
    groups: list[dict[str, Any]] = []
    in_table = False

    row_re = re.compile(
        r"^\s*(?P<covered>\d+)\s+(?P<expected>\d+)\s+(?P<score>\d+(?:\.\d+)?)\s+"
        rf"(?P<instances>{_NUM_OR_DASH})\s+\d+\s+\d+\s+\d+\s+\d+\s+\d+\s+\d+\s+"
        r"(?P<name>\S+)\s*$"
    )

    for line in lines:
        s = line.strip()
        if s.startswith("Total groups in report:"):
            m = re.search(r"(\d+)", s)
            if m:
                total_groups = int(m.group(1))
        elif s.startswith("COVERED EXPECTED SCORE") and "NAME" in s:
            in_table = True
            continue
        elif in_table:
            m = row_re.match(line)
            if m:
                full_name = m.group("name")
                short_name = full_name.split("::")[-1]
                groups.append(
                    {
                        "name": short_name,
                        "full_name": full_name,
                        "covered": int(m.group("covered")),
                        "expected": int(m.group("expected")),
                        "score_pct": round(float(m.group("score")), 2),
                    }
                )

    return total_groups or len(groups), groups


def parse_urg_asserts(path: Path) -> dict[str, int] | None:
    """Parse assertion hit summary from URG `asserts.txt`."""
    if not path.is_file():
        return None
    text = path.read_text(encoding="utf-8", errors="replace")
    summary: dict[str, int] = {}
    patterns = {
        "total": r"Total Number\s+(\d+)",
        "uncovered": r"Uncovered\s+(\d+)",
        "success": r"Success\s+(\d+)",
        "failure": r"Failure\s+(\d+)",
    }
    for key, pat in patterns.items():
        m = re.search(pat, text)
        if m:
            summary[key] = int(m.group(1))
    return summary or None


def _extract_test_name_from_vdb_path(vdb_path: str) -> tuple[str, str | None]:
    """Extract DVSim test name and seed from `.../<idx>.<test_name>.<seed>`."""
    leaf = vdb_path.strip().rstrip("/").split("/")[-1]
    m = re.match(r"^\d+\.(.+?)\.(\d+)$", leaf)
    if m:
        return m.group(1), m.group(2)
    m2 = re.match(r"^\d+\.(.+)$", leaf)
    if m2:
        return m2.group(1), None
    return leaf, None


def _parse_sim_time_ns(raw: str) -> float | None:
    m = re.match(r"^(\d+(?:\.\d+)?)\s*(fs|ps|ns|us|ms|s)$", raw.strip())
    if not m:
        return None
    val = float(m.group(1))
    unit = m.group(2)
    scale = {
        "fs": 1e-6,
        "ps": 1e-3,
        "ns": 1.0,
        "us": 1e3,
        "ms": 1e6,
        "s": 1e9,
    }[unit]
    return round(val * scale, 2)


def parse_urg_tests(path: Path) -> list[dict[str, Any]]:
    """Aggregate per-test seed counts, incremental score, and sim time from URG `tests.txt`."""
    if not path.is_file():
        return []

    lines = path.read_text(encoding="utf-8", errors="replace").splitlines()
    per_test: dict[str, dict[str, Any]] = defaultdict(
        lambda: {
            "passed": 0,
            "total": 0,
            "graded_incr_pct": 0.0,
            "sim_time_ns_list": [],
        }
    )

    mode = None
    graded_re = re.compile(
        r"^\s*\d+(?:\.\d+)?\s+(?P<incr>\d+(?:\.\d+)?)\s+(?:(?:\d+(?:\.\d+)?|--)\s+){14}(?P<loc>\S+)\s*$"
    )
    record_re = re.compile(
        r"^T\d+\s+(?P<loc>\S+)\s+.*?(?P<sim_time>\d+(?:\.\d+)?\s+(?:fs|ps|ns|us|ms|s))\s*$"
    )

    for line in lines:
        s = line.strip()
        if s.startswith("TOTAL   INCR") and "NAME" in s:
            mode = "graded"
            continue
        if s == "Tests that do not contribute to grading":
            mode = "non_graded"
            continue
        if s.startswith("TEST NO") and "TEST LOCATION" in s:
            mode = "records"
            continue
        if s.startswith("-------"):
            if mode == "graded":
                mode = None
            continue

        if mode == "graded":
            m = graded_re.match(line)
            if m:
                test_name, _ = _extract_test_name_from_vdb_path(m.group("loc"))
                per_test[test_name]["graded_incr_pct"] = round(
                    per_test[test_name]["graded_incr_pct"] + float(m.group("incr")), 2
                )
        elif mode == "records":
            m = record_re.match(line)
            if m:
                test_name, _ = _extract_test_name_from_vdb_path(m.group("loc"))
                per_test[test_name]["passed"] += 1
                per_test[test_name]["total"] += 1
                sim_ns = _parse_sim_time_ns(m.group("sim_time"))
                if sim_ns is not None:
                    per_test[test_name]["sim_time_ns_list"].append(sim_ns)

    rows: list[dict[str, Any]] = []
    for name in sorted(per_test):
        d = per_test[name]
        times = d["sim_time_ns_list"]
        avg_us = round((sum(times) / len(times)) / 1000.0, 2) if times else None
        max_us = round(max(times) / 1000.0, 2) if times else None
        rows.append(
            {
                "name": name,
                "passed": d["passed"],
                "total": d["total"],
                "pass_rate_pct": round(100.0 * d["passed"] / d["total"], 2) if d["total"] else 0.0,
                "graded_incr_pct": d["graded_incr_pct"],
                "avg_sim_us": avg_us,
                "max_sim_us": max_us,
            }
        )
    return rows


def parse_dvsim_results(path: Path) -> dict[str, Any]:
    """Parse DVSim regression results from JSON or Markdown/HTML summary."""
    raw = path.read_text(encoding="utf-8", errors="replace")

    if path.suffix.lower() == ".json":
        data = json.loads(raw)
        # Support both flat summary JSON and OpenTitan/dvsim nested `results` JSON
        if "tests_passed" in data and "tests_total" in data:
            return data
        test_rows: list[dict[str, Any]] = []
        passed = 0
        total = 0
        results_list = data.get("results") or data.get("test_results") or []
        if isinstance(results_list, list):
            for item in results_list:
                t_pass = int(item.get("passing", item.get("passed", 0)))
                t_tot = int(item.get("total", t_pass))
                passed += t_pass
                total += t_tot
                test_rows.append(
                    {
                        "name": item.get("name", "unknown"),
                        "passed": t_pass,
                        "total": t_tot,
                        "pass_rate_pct": round(100.0 * t_pass / t_tot, 2) if t_tot else 0.0,
                    }
                )
        return {
            "tests_passed": passed,
            "tests_total": total,
            "unique_tests": len(test_rows),
            "tests": test_rows,
            "failure_buckets": data.get("failure_buckets", []),
        }

    # Fallback: parse DVSim Markdown/HTML `TOTAL` row (e.g. `| TOTAL | 175 | 175 | 100.00 % |`)
    m = re.search(
        r"\|\s*\*?\*?TOTAL\*?\*?\s*\|\s*(\d+)\s*\|\s*(\d+)\s*\|\s*(\d+(?:\.\d+)?)\s*%?\s*\|",
        raw,
        flags=re.IGNORECASE,
    )
    if m:
        passed = int(m.group(1))
        total = int(m.group(2))
        return {
            "tests_passed": passed,
            "tests_total": total,
            "pass_rate_pct": round(float(m.group(3)), 2),
        }

    raise ValueError(f"Unrecognized DVSim results format in {path}")


def extract_ip_summary(
    *,
    ip: str,
    display_name: str | None = None,
    dut: str | None = None,
    category: str = "caliptra-ss",
    flow: str = "dvsim-vcs",
    stage: str = "V2",
    urg_dir: Path | None = None,
    dvsim_results: Path | None = None,
    waiver_file: Path | None = None,
    repo_dir: Path | None = None,
    links: dict[str, str] | None = None,
    notes: str | None = None,
    data_quality: str = "live",
    job_failed: bool = False,
) -> dict[str, Any]:
    """Build a canonical `ip_summary.json` object from URG and/or DVSim artifacts."""
    urg_dash: dict[str, Any] = {}
    submodules: list[dict[str, Any]] = []
    groups_count = 0
    covergroups: list[dict[str, Any]] = []
    assert_summary: dict[str, int] | None = None
    urg_tests: list[dict[str, Any]] = []

    if urg_dir is not None:
        dash_path = urg_dir / "dashboard.txt"
        if not dash_path.is_file():
            raise FileNotFoundError(f"URG dashboard.txt not found in {urg_dir}")
        urg_dash = parse_urg_dashboard(dash_path)
        submodules = parse_urg_hierarchy(urg_dir / "hierarchy.txt", max_depth=2)
        groups_count, covergroups = parse_urg_groups(urg_dir / "groups.txt")
        assert_summary = parse_urg_asserts(urg_dir / "asserts.txt")
        urg_tests = parse_urg_tests(urg_dir / "tests.txt")

    dv_reg: dict[str, Any] = {}
    if dvsim_results is not None:
        dv_reg = parse_dvsim_results(dvsim_results)

    # Determine authoritative pass/total counts
    if dv_reg and "tests_total" in dv_reg:
        tests_passed = int(dv_reg["tests_passed"])
        tests_total = int(dv_reg["tests_total"])
        test_breakdown = dv_reg.get("tests") or urg_tests
        unique_tests = dv_reg.get("unique_tests") or len(test_breakdown)
        regression_source = "dvsim"
        failure_buckets = dv_reg.get("failure_buckets", [])
    elif urg_tests:
        tests_passed = sum(t["passed"] for t in urg_tests)
        tests_total = sum(t["total"] for t in urg_tests)
        test_breakdown = urg_tests
        unique_tests = len(urg_tests)
        regression_source = "urg_passing_only"
        failure_buckets = []
    elif urg_dash.get("urg_tests_count") is not None:
        tests_passed = int(urg_dash["urg_tests_count"])
        tests_total = int(urg_dash["urg_tests_count"])
        test_breakdown = []
        unique_tests = None
        regression_source = "urg_passing_only"
        failure_buckets = []
    else:
        tests_passed = 0
        tests_total = 0
        test_breakdown = []
        unique_tests = 0
        regression_source = "none"
        failure_buckets = []

    pass_rate = round(100.0 * tests_passed / tests_total, 2) if tests_total > 0 else None

    line_pct = urg_dash.get("line_pct")
    branch_pct = urg_dash.get("branch_pct")
    cond_pct = urg_dash.get("cond_pct")
    toggle_pct = urg_dash.get("toggle_pct")
    fsm_pct = urg_dash.get("fsm_pct")
    assert_pct = urg_dash.get("assert_pct")
    func_pct = urg_dash.get("functional_pct")

    # OpenTitan-aligned Code Coverage average: mean of RTL code coverage metrics
    code_avg_pct = _mean([line_pct, branch_pct, cond_pct, toggle_pct, fsm_pct])
    # DVSim-aligned Overall Total: mean of all collected coverage metrics
    total_pct = urg_dash.get("urg_score_pct") or _mean(
        [line_pct, branch_pct, cond_pct, toggle_pct, fsm_pct, assert_pct, func_pct]
    )

    if job_failed:
        status = "FAIL"
    elif tests_total == 0:
        status = "NO_RUN"
    elif tests_passed == tests_total:
        status = "PASS"
    else:
        status = "FAIL"

    commit_sha, branch = _git_info(repo_dir)
    timestamp_utc = urg_dash.get("timestamp_utc") or dt.datetime.now(
        dt.timezone.utc
    ).strftime("%Y-%m-%dT%H:%M:%SZ")

    return {
        "schema_version": SCHEMA_VERSION,
        "ip": ip,
        "display_name": display_name or ip.upper(),
        "dut": dut or ip,
        "category": category,
        "flow": flow,
        "stage": stage,
        "status": status,
        "data_quality": data_quality,
        "regression_source": regression_source,
        "timestamp_utc": timestamp_utc,
        "commit_sha": commit_sha,
        "branch": branch,
        "simulator": urg_dash.get("simulator"),
        "waiver_file": str(waiver_file) if waiver_file else None,
        "waiver_sha256": _sha256_file(waiver_file) if waiver_file else None,
        "notes": notes,
        "regression": {
            "tests_passed": tests_passed,
            "tests_total": tests_total,
            "unique_tests": unique_tests,
            "pass_rate_pct": pass_rate,
            "failure_buckets": failure_buckets,
            "tests": test_breakdown,
        },
        "coverage": {
            "total_pct": total_pct,
            "urg_score_pct": urg_dash.get("urg_score_pct"),
            "code_avg_pct": code_avg_pct,
            "line_pct": line_pct,
            "branch_pct": branch_pct,
            "cond_pct": cond_pct,
            "toggle_pct": toggle_pct,
            "fsm_pct": fsm_pct,
            "assert_pct": assert_pct,
            "functional_pct": func_pct,
            "functional_bins_covered": urg_dash.get("functional_bins_covered"),
            "functional_bins_total": urg_dash.get("functional_bins_total"),
            "covergroups_count": groups_count,
            "assert_summary": assert_summary,
        },
        "submodules": submodules,
        "covergroups": covergroups,
        "links": links or {},
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Extract canonical IP coverage & regression JSON from VCS URG / DVSim."
    )
    parser.add_argument("--ip", required=True, help="Short IP identifier (e.g. spi_host)")
    parser.add_argument("--display-name", help="Human-friendly IP display name")
    parser.add_argument("--dut", help="Top-level DUT module name (e.g. spi_host_axi)")
    parser.add_argument("--category", default="caliptra-ss", help="Grouping category")
    parser.add_argument("--flow", default="dvsim-vcs", help="Verification flow tag")
    parser.add_argument("--stage", default="V2", help="Verification stage (V1, V2, V2S, V3)")
    parser.add_argument("--urg-dir", type=Path, help="Path to VCS URG cov_report directory")
    parser.add_argument(
        "--dvsim-results",
        type=Path,
        help="Optional path to DVSim results JSON or Markdown summary",
    )
    parser.add_argument("--waiver-file", type=Path, help="Optional .el waiver file for SHA-256")
    parser.add_argument("--repo-dir", type=Path, help="Git repo directory for commit/branch metadata")
    parser.add_argument("--dv-report-url", help="Link to per-IP DV report")
    parser.add_argument("--cov-report-url", help="Link to per-IP coverage report / Coverview")
    parser.add_argument("--testplan-url", help="Link to testplan doc")
    parser.add_argument("--notes", help="Optional notes shown in drill-down")
    parser.add_argument(
        "--job-failed",
        action="store_true",
        help="Mark IP status as FAIL even if no test/coverage artifacts were produced (e.g. build error)",
    )
    parser.add_argument(
        "--output", "-o", type=Path, required=True, help="Output path for ip_summary.json"
    )
    args = parser.parse_args(argv)

    links = {}
    if args.dv_report_url:
        links["dv_report"] = args.dv_report_url
    if args.cov_report_url:
        links["cov_report"] = args.cov_report_url
    if args.testplan_url:
        links["testplan"] = args.testplan_url

    summary = extract_ip_summary(
        ip=args.ip,
        display_name=args.display_name,
        dut=args.dut,
        category=args.category,
        flow=args.flow,
        stage=args.stage,
        urg_dir=args.urg_dir,
        dvsim_results=args.dvsim_results,
        waiver_file=args.waiver_file,
        repo_dir=args.repo_dir,
        links=links,
        notes=args.notes,
        job_failed=args.job_failed,
    )

    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {args.output} ({summary['ip']}: {summary['regression']['tests_passed']}/{summary['regression']['tests_total']} passing, code={summary['coverage']['code_avg_pct']}%, func={summary['coverage']['functional_pct']}%)")
    return 0


if __name__ == "__main__":
    sys.exit(main())

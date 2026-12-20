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

"""Aggregate per-IP JSON files into dashboard_data.json, index.html, and Markdown summary.

Zero third-party dependencies (Python 3.9+ stdlib only).
"""

from __future__ import annotations

import argparse
import datetime as dt
import json
import shutil
import sys
from pathlib import Path
from typing import Any


def _avg(values: list[float | None]) -> float | None:
    clean = [v for v in values if v is not None]
    if not clean:
        return None
    return round(sum(clean) / len(clean), 2)


def _fmt_pct(val: float | None) -> str:
    return f"{val:.2f}%" if val is not None else "—"


def compute_aggregate(ips: list[dict[str, Any]]) -> dict[str, Any]:
    """Compute top-level KPI rollups across all IPs."""
    passed_sum = sum((ip.get("regression") or {}).get("tests_passed") or 0 for ip in ips)
    total_sum = sum((ip.get("regression") or {}).get("tests_total") or 0 for ip in ips)
    pass_rate = round(100.0 * passed_sum / total_sum, 2) if total_sum else None

    passing_ips = sum(1 for ip in ips if ip.get("status") == "PASS")
    failing_ips = sum(1 for ip in ips if ip.get("status") == "FAIL")
    live_ips = sum(1 for ip in ips if ip.get("data_quality") == "live")

    return {
        "ip_count": len(ips),
        "live_ip_count": live_ips,
        "passing_ip_count": passing_ips,
        "failing_ip_count": failing_ips,
        "tests_passed": passed_sum,
        "tests_total": total_sum,
        "pass_rate_pct": pass_rate,
        "mean_code_cov_pct": _avg([(ip.get("coverage") or {}).get("code_avg_pct") for ip in ips]),
        "mean_func_cov_pct": _avg([(ip.get("coverage") or {}).get("functional_pct") for ip in ips]),
        "mean_assert_cov_pct": _avg([(ip.get("coverage") or {}).get("assert_pct") for ip in ips]),
        "mean_total_cov_pct": _avg([(ip.get("coverage") or {}).get("total_pct") for ip in ips]),
    }


def render_markdown_summary(data: dict[str, Any]) -> str:
    """Emit an OpenTitan-style Markdown summary table suitable for docs/CaliptraSSCoverage.md."""
    lines = [
        "# Caliptra Subsystem DV Regression & Coverage Summary",
        "",
        f"_Generated: {data['generated_at_utc']} · Repo: `{data['project']['repo']}` · Branch: `{data['project']['branch']}`_",
        "",
        "| IP / Block | Flow | Stage | Status | Passing / Total | Pass Rate | Code Cov | Line | Branch | Cond | Toggle | FSM | Assert | Func Cov | Data |",
        "| :--- | :--- | :---: | :---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :---: |",
    ]

    for ip in data["ips"]:
        reg = ip.get("regression") or {}
        cov = ip.get("coverage") or {}
        t_pass = reg.get("tests_passed")
        t_tot = reg.get("tests_total")
        tests_str = f"{t_pass}/{t_tot}" if t_tot else "—"
        lines.append(
            f"| **{ip['display_name']}** | `{ip['flow']}` | {ip.get('stage', '—')} | {ip.get('status', '—')} "
            f"| {tests_str} | {_fmt_pct(reg.get('pass_rate_pct'))} "
            f"| {_fmt_pct(cov.get('code_avg_pct'))} | {_fmt_pct(cov.get('line_pct'))} "
            f"| {_fmt_pct(cov.get('branch_pct'))} | {_fmt_pct(cov.get('cond_pct'))} "
            f"| {_fmt_pct(cov.get('toggle_pct'))} | {_fmt_pct(cov.get('fsm_pct'))} "
            f"| {_fmt_pct(cov.get('assert_pct'))} | {_fmt_pct(cov.get('functional_pct'))} "
            f"| {ip.get('data_quality', 'live').upper()} |"
        )

    agg = data["summary"]
    lines.append(
        f"| **TOTAL / MEAN ({agg['ip_count']} IPs)** | — | — | {agg['passing_ip_count']}P / {agg['failing_ip_count']}F "
        f"| **{agg['tests_passed']}/{agg['tests_total']}** | **{_fmt_pct(agg['pass_rate_pct'])}** "
        f"| **{_fmt_pct(agg['mean_code_cov_pct'])}** | — | — | — | — | — "
        f"| **{_fmt_pct(agg['mean_assert_cov_pct'])}** | **{_fmt_pct(agg['mean_func_cov_pct'])}** | — |"
    )
    lines.append("")
    return "\n".join(lines)


def build_dashboard(
    *,
    ip_json_paths: list[Path],
    manifest_path: Path | None,
    history_path: Path | None,
    web_src_dir: Path,
    out_dir: Path,
    repo_name: str = "chipsalliance/caliptra-ss",
    branch: str = "main",
    inline_bundle: bool = True,
) -> dict[str, Any]:
    """Merge IP summaries, update history, and generate the static web dashboard."""
    ips_by_id: dict[str, dict[str, Any]] = {}

    # 1. Load optional manifest (external / baseline / planned rows) first
    if manifest_path and manifest_path.is_file():
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        for entry in manifest.get("ips", []):
            ips_by_id[entry["ip"]] = entry

    # 2. Live extracted IP JSON files override manifest entries with matching `ip`
    for path in sorted(ip_json_paths):
        entry = json.loads(path.read_text(encoding="utf-8"))
        ips_by_id[entry["ip"]] = entry

    # Sort: live DVSim first, then by category and name
    quality_rank = {"live": 0, "verified-snapshot": 1, "baseline": 2, "sample": 3}
    ips = sorted(
        ips_by_id.values(),
        key=lambda x: (
            quality_rank.get(x.get("data_quality", "sample"), 9),
            x.get("category", ""),
            x.get("ip", ""),
        ),
    )

    history: dict[str, Any] = {}
    if history_path and history_path.is_file():
        history = json.loads(history_path.read_text(encoding="utf-8"))

    # Attach per-IP history arrays if present
    for ip in ips:
        if ip["ip"] in history and not ip.get("history"):
            ip["history"] = history[ip["ip"]]

    generated_at = dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    dashboard_data = {
        "schema_version": 1,
        "generated_at_utc": generated_at,
        "project": {
            "name": "Caliptra Subsystem",
            "subtitle": "Hardware Verification Coverage & Regression Dashboard",
            "repo": repo_name,
            "branch": branch,
            "modeled_after": "OpenTitan DV Dashboard (reports.opentitan.org)",
        },
        "thresholds": {
            "pass_rate_green": 100.0,
            "pass_rate_amber": 80.0,
            "coverage_green": 90.0,
            "coverage_amber": 75.0,
        },
        "summary": compute_aggregate(ips),
        "ips": ips,
    }

    out_dir.mkdir(parents=True, exist_ok=True)
    data_json_str = json.dumps(dashboard_data, indent=2)
    (out_dir / "dashboard_data.json").write_text(data_json_str + "\n", encoding="utf-8")
    (out_dir / "coverage_summary.md").write_text(
        render_markdown_summary(dashboard_data), encoding="utf-8"
    )

    html_template = (web_src_dir / "index.html").read_text(encoding="utf-8")
    css_src = (web_src_dir / "styles.css").read_text(encoding="utf-8")
    js_src = (web_src_dir / "app.js").read_text(encoding="utf-8")

    # Escape `</script>` defensively for inline JSON embedding
    safe_json = data_json_str.replace("</", "<\\/")

    if inline_bundle:
        rendered = html_template.replace(
            '<link rel="stylesheet" href="styles.css">',
            f"<style>\n{css_src}\n</style>",
        )
        rendered = rendered.replace(
            "<!-- EMBEDDED_DATA_PLACEHOLDER -->",
            f'<script id="embedded-dashboard-data" type="application/json">\n{safe_json}\n</script>',
        )
        rendered = rendered.replace(
            '<script src="app.js"></script>',
            f"<script>\n{js_src}\n</script>",
        )
        (out_dir / "index.html").write_text(rendered, encoding="utf-8")
    else:
        rendered = html_template.replace(
            "<!-- EMBEDDED_DATA_PLACEHOLDER -->",
            f'<script id="embedded-dashboard-data" type="application/json">\n{safe_json}\n</script>',
        )
        (out_dir / "index.html").write_text(rendered, encoding="utf-8")
        shutil.copy2(web_src_dir / "styles.css", out_dir / "styles.css")
        shutil.copy2(web_src_dir / "app.js", out_dir / "app.js")

    return dashboard_data


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Build OpenTitan-style Coverage & Regression Dashboard from IP JSONs."
    )
    parser.add_argument(
        "--ip-json",
        action="append",
        default=[],
        type=Path,
        help="Path to an ip_summary.json file (repeatable)",
    )
    parser.add_argument(
        "--ip-dir",
        type=Path,
        help="Directory containing per-IP *.json files",
    )
    parser.add_argument(
        "--manifest",
        type=Path,
        help="Optional manifest JSON containing external/baseline/sample IP entries",
    )
    parser.add_argument(
        "--history",
        type=Path,
        help="Optional rolling history JSON keyed by IP id",
    )
    parser.add_argument(
        "--web-src",
        type=Path,
        default=Path(__file__).resolve().parent / "web",
        help="Directory containing index.html, styles.css, app.js",
    )
    parser.add_argument(
        "--output-dir",
        "-o",
        type=Path,
        default=Path(__file__).resolve().parent / "dist",
        help="Output directory for built dashboard",
    )
    parser.add_argument("--repo", default="chipsalliance/caliptra-ss")
    parser.add_argument("--branch", default="main")
    parser.add_argument(
        "--no-inline",
        action="store_true",
        help="Keep styles.css and app.js as separate files instead of single-file index.html",
    )
    args = parser.parse_args(argv)

    ip_paths = list(args.ip_json)
    if args.ip_dir and args.ip_dir.is_dir():
        ip_paths.extend(sorted(args.ip_dir.glob("*.json")))

    data = build_dashboard(
        ip_json_paths=ip_paths,
        manifest_path=args.manifest,
        history_path=args.history,
        web_src_dir=args.web_src,
        out_dir=args.output_dir,
        repo_name=args.repo,
        branch=args.branch,
        inline_bundle=not args.no_inline,
    )
    agg = data["summary"]
    print(
        f"Built dashboard in {args.output_dir}: {agg['ip_count']} IPs "
        f"({agg['tests_passed']}/{agg['tests_total']} tests, "
        f"code={agg['mean_code_cov_pct']}%, func={agg['mean_func_cov_pct']}%)"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())

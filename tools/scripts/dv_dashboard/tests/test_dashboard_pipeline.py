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
"""Unit tests for the DV dashboard URG/DVSim extractor and HTML builder."""

from __future__ import annotations

import hashlib
import json
import sys
import tempfile
import unittest
from pathlib import Path

DASH_DIR = Path(__file__).resolve().parent.parent
FIXTURES_DIR = Path(__file__).resolve().parent / "fixtures"
sys.path.insert(0, str(DASH_DIR))

import build_dashboard  # noqa: E402
import extract_urg_dvsim  # noqa: E402


class TestDashboardPipeline(unittest.TestCase):
    def test_extract_urg_fixtures(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            waiver = Path(td) / "waivers.el"
            waiver_bytes = b"// sample waiver\n"
            waiver.write_bytes(waiver_bytes)

            summary = extract_urg_dvsim.extract_ip_summary(
                ip="sample_ip",
                display_name="Sample IP",
                dut="sample_ip_top",
                stage="V2S",
                urg_dir=FIXTURES_DIR,
                waiver_file=waiver,
            )

        self.assertEqual(summary["status"], "PASS")
        self.assertEqual(summary["regression_source"], "urg_passing_only")
        self.assertEqual(summary["simulator"], "VCS W-2024.09-SP2-1")
        self.assertEqual(summary["timestamp_utc"], "2026-11-17T17:45:41Z")
        self.assertEqual(summary["waiver_sha256"], hashlib.sha256(waiver_bytes).hexdigest())

        reg = summary["regression"]
        self.assertEqual(reg["tests_passed"], 3)
        self.assertEqual(reg["tests_total"], 3)
        self.assertEqual(reg["unique_tests"], 2)
        self.assertEqual(reg["pass_rate_pct"], 100.0)
        by_name = {t["name"]: t for t in reg["tests"]}
        self.assertEqual(by_name["ip_smoke"]["passed"], 2)
        self.assertAlmostEqual(by_name["ip_smoke"]["avg_sim_us"], 15.0, places=2)
        self.assertAlmostEqual(by_name["ip_smoke"]["graded_incr_pct"], 80.0, places=2)
        self.assertEqual(by_name["ip_stress"]["passed"], 1)

        cov = summary["coverage"]
        self.assertAlmostEqual(cov["urg_score_pct"], 96.40, places=2)
        self.assertAlmostEqual(cov["line_pct"], 99.50, places=2)
        self.assertAlmostEqual(cov["cond_pct"], 95.00, places=2)
        self.assertAlmostEqual(cov["toggle_pct"], 90.00, places=2)
        self.assertAlmostEqual(cov["fsm_pct"], 95.00, places=2)
        self.assertAlmostEqual(cov["branch_pct"], 98.00, places=2)
        self.assertAlmostEqual(cov["code_avg_pct"], 95.50, places=2)
        self.assertAlmostEqual(cov["assert_pct"], 100.00, places=2)
        self.assertAlmostEqual(cov["functional_pct"], 97.30, places=2)
        self.assertEqual(cov["functional_bins_covered"], 72)
        self.assertEqual(cov["functional_bins_total"], 74)
        self.assertEqual(cov["covergroups_count"], 2)
        self.assertEqual(cov["assert_summary"]["total"], 6)
        self.assertEqual(cov["assert_summary"]["success"], 6)

        sub_names = [s["name"] for s in summary["submodules"]]
        self.assertEqual(sub_names, ["dut", "u_core", "u_gasket"])

    def test_dvsim_results_override_tracks_failures(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            dvsim_json = Path(td) / "results.json"
            dvsim_json.write_text(
                json.dumps(
                    {
                        "results": [
                            {"name": "ip_smoke", "passing": 10, "total": 10},
                            {"name": "ip_stress", "passing": 8, "total": 10},
                        ]
                    }
                ),
                encoding="utf-8",
            )
            summary = extract_urg_dvsim.extract_ip_summary(
                ip="sample_ip",
                urg_dir=FIXTURES_DIR,
                dvsim_results=dvsim_json,
            )

        self.assertEqual(summary["status"], "FAIL")
        self.assertEqual(summary["regression_source"], "dvsim")
        self.assertEqual(summary["regression"]["tests_passed"], 18)
        self.assertEqual(summary["regression"]["tests_total"], 20)
        self.assertAlmostEqual(summary["regression"]["pass_rate_pct"], 90.0, places=2)

    def test_dvsim_markdown_summary_parsing(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            md_path = Path(td) / "summary.md"
            md_path.write_text(
                "| NAME | PASSING | TOTAL | PASS RATE |\n"
                "| --- | ---: | ---: | ---: |\n"
                "| **TOTAL** | 175 | 175 | 100.00 % |\n",
                encoding="utf-8",
            )
            summary = extract_urg_dvsim.extract_ip_summary(
                ip="sample_ip",
                urg_dir=FIXTURES_DIR,
                dvsim_results=md_path,
            )

        self.assertEqual(summary["status"], "PASS")
        self.assertEqual(summary["regression"]["tests_passed"], 175)
        self.assertEqual(summary["regression"]["tests_total"], 175)

    def test_end_to_end_dashboard_build(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            ip_json = td_path / "spi_host.json"
            summary = extract_urg_dvsim.extract_ip_summary(
                ip="spi_host",
                display_name="SPI Host (spi_host_axi)",
                dut="spi_host_axi",
                stage="V2S",
                urg_dir=FIXTURES_DIR,
            )
            ip_json.write_text(json.dumps(summary), encoding="utf-8")

            out_dir = td_path / "dist"
            data = build_dashboard.build_dashboard(
                ip_json_paths=[ip_json],
                manifest_path=None,
                history_path=None,
                web_src_dir=DASH_DIR / "web",
                out_dir=out_dir,
                inline_bundle=True,
            )
            self.assertEqual([x["ip"] for x in data["ips"]], ["spi_host"])
            self.assertEqual(data["ips"][0]["data_quality"], "live")
            html = (out_dir / "index.html").read_text(encoding="utf-8")
            self.assertIn("embedded-dashboard-data", html)
            self.assertNotIn("EMBEDDED_DATA_PLACEHOLDER", html)
            self.assertIn("CALIPTRA_SS_BATCH_SIM", html)
            md = (out_dir / "coverage_summary.md").read_text(encoding="utf-8")
            self.assertIn("SPI Host (spi_host_axi)", md)

    def test_empty_nightly_and_job_failed(self) -> None:
        failed = extract_urg_dvsim.extract_ip_summary(
            ip="broken_ip",
            urg_dir=None,
            dvsim_results=None,
            job_failed=True,
        )
        self.assertEqual(failed["status"], "FAIL")

        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td) / "dist"
            data = build_dashboard.build_dashboard(
                ip_json_paths=[],
                manifest_path=None,
                history_path=None,
                web_src_dir=DASH_DIR / "web",
                out_dir=out_dir,
                inline_bundle=True,
            )
            self.assertEqual(data["ips"], [])
            self.assertEqual(data["summary"]["ip_count"], 0)


if __name__ == "__main__":
    unittest.main()

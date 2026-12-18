# Caliptra-SS DV Coverage & Regression Dashboard

Zero-dependency (Python 3 stdlib + vanilla HTML/CSS/JS) tooling to generate an OpenTitan-style (`reports.opentitan.org` / `util/dvsim/style.css`) nightly DV regression and coverage dashboard for `caliptra-ss` IPs.

## Files

- `extract_urg_dvsim.py` — Parses Synopsys VCS URG text reports (`dashboard.txt`, `hierarchy.txt`, `groups.txt`, `asserts.txt`, `tests.txt`) and optional DVSim results JSON/Markdown into a canonical per-IP JSON file (including waiver `.el` SHA-256 and git metadata).
- `build_dashboard.py` — Merges per-IP JSON files (and optional rolling `history.json`) produced by nightly runs into:
  - `index.html` (self-contained single-file dashboard by default; pass `--no-inline` for separate assets)
  - `dashboard_data.json` (combined metrics dataset)
  - `coverage_summary.md` (Markdown summary table)
- `web/` — Static HTML, CSS (OpenTitan `#3D1067` headers and `.cna`/`.c0`–`.c10` color scale), and JS (sorting, filtering, per-IP drill-down view, SVG trend plot, CSV export).
- `nightly-dashboard.example.yml` — Reference GitHub Actions snippet showing how to integrate with `.github/workflows/nightly-runner.yml` once a publishing target is chosen.
- `tests/` — Self-contained unit tests and synthetic URG fixtures.

Only IPs that actually execute in `nightly-runner.yml` and emit `<ip>.json` appear on the dashboard (if a nightly IP job fails before generating coverage, pass `--job-failed` so it is recorded as `FAIL` instead of silently dropped).

## Quick Start

1. Extract metrics for an IP after running `dvsim <cfg> -t vcs -i nightly --cov`:

   ```bash
   python3 tools/scripts/dv_dashboard/extract_urg_dvsim.py \
     --ip spi_host \
     --display-name "SPI Host (spi_host_axi)" \
     --dut spi_host_axi \
     --stage V2S \
     --urg-dir /path/to/cov_report \
     --dvsim-results /path/to/results.json \
     --waiver-file src/spi_host/config/cov_waivers.el \
     --repo-dir . \
     -o /tmp/dv_metrics/spi_host.json
   ```

   > **Note:** VCS DVSim deletes failing test VDBs prior to URG merge. Always pass `--dvsim-results` in CI so total and failing seed counts are authoritative.

2. Build the dashboard:

   ```bash
   python3 tools/scripts/dv_dashboard/build_dashboard.py \
     --ip-dir /tmp/dv_metrics \
     -o /tmp/dv_dashboard_dist
   ```

3. Open `/tmp/dv_dashboard_dist/index.html` directly in a browser (or serve via `python3 -m http.server -d /tmp/dv_dashboard_dist 8080`).

## Running Unit Tests

```bash
python3 -m unittest discover -s tools/scripts/dv_dashboard/tests -v
```

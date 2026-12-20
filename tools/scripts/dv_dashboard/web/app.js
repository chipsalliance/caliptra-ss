/*
 * SPDX-License-Identifier: Apache-2.0
 *
 * Copyright 2026 Google LLC
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 * http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 */

/* OpenTitan-Style DVSim Coverage & Regression Dashboard */

(function () {
  "use strict";

  const state = {
    data: null,
    search: "",
    category: "all",
    compact: false,
    sortKey: "default",
    sortDir: "asc",
    selectedIpId: null,
    cgSearch: "",
  };

  /* ---------- Formatting & OpenTitan .c0-.c10 Color Scale ---------- */

  function esc(val) {
    return String(val ?? "")
      .replace(/&/g, "&amp;")
      .replace(/</g, "&lt;")
      .replace(/>/g, "&gt;")
      .replace(/"/g, "&quot;");
  }

  /**
   * Exact OpenTitan dvsim percentage-to-CSS-class mapping:
   *   N/A      -> cna
   *   0..9.99  -> c0
   *   ...
   *   90..99.9 -> c9
   *   100      -> c10
   */
  function otColorClass(pct) {
    if (typeof pct !== "number" || Number.isNaN(pct)) return "cna";
    if (pct >= 100) return "c10";
    if (pct < 0) return "c0";
    return "c" + Math.floor(pct / 10);
  }

  function fmtPct(pct) {
    if (typeof pct !== "number" || Number.isNaN(pct)) return "--";
    return pct.toFixed(2) + " %";
  }

  function fmtInt(n) {
    if (typeof n !== "number" || Number.isNaN(n)) return "--";
    return n.toLocaleString("en-US");
  }

  function fmtTimestamp(iso) {
    if (!iso) return "N/A";
    const d = new Date(iso);
    if (Number.isNaN(d.getTime())) return iso;
    return d.toUTCString();
  }

  function statusBadge(ip) {
    if (ip.status === "FAIL") {
      return '<span class="row-badge badge-fail" title="Nightly job or tests failed">FAIL</span>';
    }
    return "";
  }

  function meanOf(list, getter) {
    const vals = list.map(getter).filter((v) => typeof v === "number" && !Number.isNaN(v));
    if (!vals.length) return null;
    return vals.reduce((acc, v) => acc + v, 0) / vals.length;
  }

  function matchesCategory(ip) {
    if (state.category === "all") return true;
    if (state.category === "failing") {
      const reg = ip.regression || {};
      const cov = ip.coverage || {};
      return (
        ip.status === "FAIL" ||
        (typeof reg.pass_rate_pct === "number" && reg.pass_rate_pct < 100) ||
        (typeof cov.code_avg_pct === "number" && cov.code_avg_pct < 90) ||
        (typeof cov.functional_pct === "number" && cov.functional_pct < 90)
      );
    }
    return true;
  }

  function sortVal(ip, key) {
    const reg = ip.regression || {};
    const cov = ip.coverage || {};
    switch (key) {
      case "display_name": return (ip.ip || ip.display_name || "").toLowerCase();
      case "tests_passed": return reg.tests_passed ?? -1;
      case "tests_total": return reg.tests_total ?? -1;
      case "pass_rate_pct": return reg.pass_rate_pct ?? -1;
      case "line_pct": return cov.line_pct ?? -1;
      case "branch_pct": return cov.branch_pct ?? -1;
      case "cond_pct": return cov.cond_pct ?? -1;
      case "toggle_pct": return cov.toggle_pct ?? -1;
      case "fsm_pct": return cov.fsm_pct ?? -1;
      case "code_avg_pct": return cov.code_avg_pct ?? -1;
      case "assert_pct": return cov.assert_pct ?? -1;
      case "functional_pct": return cov.functional_pct ?? -1;
      case "total_pct": return cov.total_pct ?? -1;
      default: return 0;
    }
  }

  function getFilteredIps() {
    if (!state.data) return [];
    const q = state.search.trim().toLowerCase();
    let list = state.data.ips.filter((ip) => {
      if (!matchesCategory(ip)) return false;
      if (q) {
        const hay = [ip.ip, ip.display_name, ip.dut, ip.flow, ip.stage].filter(Boolean).join(" ").toLowerCase();
        if (!hay.includes(q)) return false;
      }
      return true;
    });

    if (state.sortKey !== "default") {
      const dir = state.sortDir === "asc" ? 1 : -1;
      list = [...list].sort((a, b) => {
        const av = sortVal(a, state.sortKey);
        const bv = sortVal(b, state.sortKey);
        if (av < bv) return -1 * dir;
        if (av > bv) return 1 * dir;
        return 0;
      });
    }
    return list;
  }

  /* ---------- Summary View Rendering ---------- */

  function renderSummary() {
    const proj = state.data.project || {};
    const repo = proj.repo || "chipsalliance/caliptra-ss";
    const branch = proj.branch || "main";
    const firstCommit = (state.data.ips.find((x) => x.commit_sha) || {}).commit_sha;

    document.getElementById("report-title").textContent = "CALIPTRA_SS_BATCH_SIM Simulation Results";
    document.getElementById("report-subtitle").textContent =
      `${proj.name || "Caliptra Subsystem"} Nightly DV Regression & Coverage Summary`;

    const revHtml = firstCommit
      ? `<a href="https://github.com/${esc(repo)}/commit/${esc(firstCommit)}" target="_blank" rel="noopener noreferrer"><code>${esc(firstCommit.slice(0, 10))}</code></a>`
      : "<code>N/A</code>";

    document.getElementById("report-meta").innerHTML =
      `<strong>Timestamp:</strong> ${esc(fmtTimestamp(state.data.generated_at_utc))} &nbsp;|&nbsp; ` +
      `<strong>GitHub Revision:</strong> ${revHtml} &nbsp;|&nbsp; ` +
      `<strong>Branch:</strong> <code>${esc(branch)}</code> &nbsp;|&nbsp; ` +
      `<strong>Tool:</strong> <code>vcs</code>`;

    const table = document.getElementById("summary-table");
    table.classList.toggle("compact-mode", state.compact);

    table.querySelectorAll("thead th.sortable").forEach((th) => {
      const ind = th.querySelector(".sort-ind");
      if (th.dataset.sort === state.sortKey) {
        ind.textContent = state.sortDir === "asc" ? "▲" : "▼";
      } else {
        ind.textContent = "";
      }
    });

    const ips = getFilteredIps();
    const tbody = document.getElementById("summary-tbody");
    const tfoot = document.getElementById("summary-tfoot");
    const empty = document.getElementById("empty-msg");

    if (!ips.length) {
      tbody.innerHTML = "";
      tfoot.innerHTML = "";
      if (!state.data.ips.length) {
        empty.innerHTML =
          "No nightly IP results yet. IPs appear here automatically once they run in <code>nightly-runner.yml</code>.";
      } else {
        empty.innerHTML =
          'No matching IPs. <button type="button" class="ot-link-btn" id="reset-filters-btn">Reset filters</button>';
        const resetBtn = document.getElementById("reset-filters-btn");
        if (resetBtn) {
          resetBtn.addEventListener("click", resetFilters);
        }
      }
      empty.hidden = false;
      return;
    }
    empty.hidden = true;

    tbody.innerHTML = ips
      .map((ip) => {
        const reg = ip.regression || {};
        const cov = ip.coverage || {};
        const hasTests = typeof reg.tests_total === "number" && reg.tests_total > 0;
        const label = ip.ip.toUpperCase();
        const titleHint = `${ip.display_name || ip.ip} (DUT: ${ip.dut || ip.ip}, Flow: ${ip.flow || "—"}, Stage: ${ip.stage || "—"})`;

        return `
          <tr>
            <td class="col-name" title="${esc(titleHint)}">
              <button type="button" class="ip-link" data-open-ip="${esc(ip.ip)}">${esc(label)}</button>
              ${statusBadge(ip)}
            </td>
            <td>${hasTests ? fmtInt(reg.tests_passed) : "--"}</td>
            <td>${hasTests ? fmtInt(reg.tests_total) : "--"}</td>
            <td class="${otColorClass(reg.pass_rate_pct)}">${fmtPct(reg.pass_rate_pct)}</td>
            <td class="col-detail ${otColorClass(cov.line_pct)}">${fmtPct(cov.line_pct)}</td>
            <td class="col-detail ${otColorClass(cov.branch_pct)}">${fmtPct(cov.branch_pct)}</td>
            <td class="col-detail ${otColorClass(cov.cond_pct)}">${fmtPct(cov.cond_pct)}</td>
            <td class="col-detail ${otColorClass(cov.toggle_pct)}">${fmtPct(cov.toggle_pct)}</td>
            <td class="col-detail ${otColorClass(cov.fsm_pct)}">${fmtPct(cov.fsm_pct)}</td>
            <td class="${otColorClass(cov.code_avg_pct)}">${fmtPct(cov.code_avg_pct)}</td>
            <td class="${otColorClass(cov.assert_pct)}">${fmtPct(cov.assert_pct)}</td>
            <td class="${otColorClass(cov.functional_pct)}" title="${cov.functional_bins_total ? `${cov.functional_bins_covered}/${cov.functional_bins_total} bins` : ""}">${fmtPct(cov.functional_pct)}</td>
            <td class="${otColorClass(cov.total_pct)}">${fmtPct(cov.total_pct)}</td>
          </tr>
        `;
      })
      .join("");

    // TOTAL row at bottom (matching OpenTitan summary footer)
    const sumPass = ips.reduce((s, ip) => s + ((ip.regression && ip.regression.tests_passed) || 0), 0);
    const sumTot = ips.reduce((s, ip) => s + ((ip.regression && ip.regression.tests_total) || 0), 0);
    const sumRate = sumTot > 0 ? (100 * sumPass) / sumTot : null;

    const avgLine = meanOf(ips, (ip) => ip.coverage?.line_pct);
    const avgBranch = meanOf(ips, (ip) => ip.coverage?.branch_pct);
    const avgCond = meanOf(ips, (ip) => ip.coverage?.cond_pct);
    const avgToggle = meanOf(ips, (ip) => ip.coverage?.toggle_pct);
    const avgFsm = meanOf(ips, (ip) => ip.coverage?.fsm_pct);
    const avgCode = meanOf(ips, (ip) => ip.coverage?.code_avg_pct);
    const avgAssert = meanOf(ips, (ip) => ip.coverage?.assert_pct);
    const avgFunc = meanOf(ips, (ip) => ip.coverage?.functional_pct);
    const avgTotal = meanOf(ips, (ip) => ip.coverage?.total_pct);

    tfoot.innerHTML = `
      <tr>
        <td class="col-name">TOTAL (${ips.length} ${ips.length === 1 ? "IP" : "IPs"})</td>
        <td>${sumTot > 0 ? fmtInt(sumPass) : "--"}</td>
        <td>${sumTot > 0 ? fmtInt(sumTot) : "--"}</td>
        <td class="${otColorClass(sumRate)}">${fmtPct(sumRate)}</td>
        <td class="col-detail ${otColorClass(avgLine)}">${fmtPct(avgLine)}</td>
        <td class="col-detail ${otColorClass(avgBranch)}">${fmtPct(avgBranch)}</td>
        <td class="col-detail ${otColorClass(avgCond)}">${fmtPct(avgCond)}</td>
        <td class="col-detail ${otColorClass(avgToggle)}">${fmtPct(avgToggle)}</td>
        <td class="col-detail ${otColorClass(avgFsm)}">${fmtPct(avgFsm)}</td>
        <td class="${otColorClass(avgCode)}">${fmtPct(avgCode)}</td>
        <td class="${otColorClass(avgAssert)}">${fmtPct(avgAssert)}</td>
        <td class="${otColorClass(avgFunc)}">${fmtPct(avgFunc)}</td>
        <td class="${otColorClass(avgTotal)}">${fmtPct(avgTotal)}</td>
      </tr>
    `;

    tbody.querySelectorAll("[data-open-ip]").forEach((btn) => {
      btn.addEventListener("click", () => openDetail(btn.dataset.openIp));
    });
  }

  /* ---------- Per-IP Report View (mirrors reports.opentitan.org/hw/ip/<ip>/dv/latest/report.html) ---------- */

  function renderTrendSvg(history) {
    if (!history || history.length < 2) {
      return '<div style="text-align:center;color:#666;font-size:12.5px;padding:12px;">Not enough nightly snapshots recorded for trend plot yet.</div>';
    }

    const W = 760;
    const H = 185;
    const padL = 46;
    const padR = 18;
    const padT = 16;
    const padB = 28;
    const plotW = W - padL - padR;
    const plotH = H - padT - padB;

    const vals = [];
    history.forEach((h) => {
      [h.pass_rate_pct, h.code_avg_pct, h.functional_pct].forEach((v) => {
        if (typeof v === "number") vals.push(v);
      });
    });
    const minV = vals.length ? Math.min(...vals) : 50;
    const yMin = Math.max(0, Math.floor((minV - 8) / 10) * 10);
    const yMax = 100;

    const xAt = (i) => padL + (plotW * i) / (history.length - 1);
    const yAt = (v) => padT + plotH * (1 - (v - yMin) / Math.max(1, yMax - yMin));

    const ticks = [yMin, Math.round((yMin + yMax) / 2), yMax];
    const grid = ticks
      .map((t) => {
        const y = yAt(t);
        return `<line x1="${padL}" y1="${y}" x2="${W - padR}" y2="${y}" stroke="#dcdcdc" stroke-dasharray="3 3" />` +
               `<text x="${padL - 8}" y="${y + 4}" text-anchor="end" font-size="11" fill="#555">${t}%</text>`;
      })
      .join("");

    const xLabels = history
      .map((h, i) => `<text x="${xAt(i)}" y="${H - 6}" text-anchor="middle" font-size="10.5" fill="#555">${esc((h.date || "").slice(5))}</text>`)
      .join("");

    function lineFor(key, color) {
      const pts = history
        .map((h, i) => (typeof h[key] === "number" ? { x: xAt(i), y: yAt(h[key]), v: h[key], d: h.date } : null))
        .filter(Boolean);
      if (!pts.length) return "";
      const d = pts.map((p, idx) => `${idx === 0 ? "M" : "L"}${p.x.toFixed(1)},${p.y.toFixed(1)}`).join(" ");
      const dots = pts
        .map((p) => `<circle cx="${p.x.toFixed(1)}" cy="${p.y.toFixed(1)}" r="3.5" fill="${color}" stroke="#fff" stroke-width="1.2"><title>${esc(p.d)}: ${p.v.toFixed(2)} %</title></circle>`)
        .join("");
      return `<path d="${d}" fill="none" stroke="${color}" stroke-width="2.2" />${dots}`;
    }

    return `
      <div class="trend-legend">
        <span><i class="trend-dot" style="background:#2e9d34"></i>Pass Rate</span>
        <span><i class="trend-dot" style="background:#3D1067"></i>Code Coverage</span>
        <span><i class="trend-dot" style="background:#d97706"></i>Functional Coverage</span>
      </div>
      <svg class="trend-svg" viewBox="0 0 ${W} ${H}" role="img" aria-label="Nightly pass rate and coverage trend">
        ${grid}
        ${xLabels}
        ${lineFor("pass_rate_pct", "#2e9d34")}
        ${lineFor("code_avg_pct", "#3D1067")}
        ${lineFor("functional_pct", "#d97706")}
      </svg>
    `;
  }

  function renderCovergroupsTable(ip) {
    const cgs = ip.covergroups || [];
    const wrap = document.getElementById("detail-cg-table-wrap");
    const summaryEl = document.getElementById("detail-cg-summary");
    const cov = ip.coverage || {};

    if (!cgs.length) {
      document.getElementById("detail-cg-section").hidden = true;
      return;
    }
    document.getElementById("detail-cg-section").hidden = false;

    const q = state.cgSearch.trim().toLowerCase();
    const filtered = q ? cgs.filter((g) => (g.full_name || g.name).toLowerCase().includes(q)) : cgs;
    summaryEl.textContent =
      `Showing ${filtered.length} of ${cgs.length} covergroups` +
      (cov.functional_bins_total ? ` (${cov.functional_bins_covered}/${cov.functional_bins_total} bins)` : "");

    wrap.innerHTML = `
      <table class="ot-table">
        <thead>
          <tr>
            <th class="col-name">Covergroup Name</th>
            <th>Covered Bins</th>
            <th>Expected Bins</th>
            <th>Score</th>
          </tr>
        </thead>
        <tbody>
          ${filtered
            .map(
              (g) => `
              <tr>
                <td class="col-name" title="${esc(g.full_name || g.name)}"><code>${esc(g.name)}</code></td>
                <td>${fmtInt(g.covered)}</td>
                <td>${fmtInt(g.expected)}</td>
                <td class="${otColorClass(g.score_pct)}">${fmtPct(g.score_pct)}</td>
              </tr>
            `
            )
            .join("")}
        </tbody>
      </table>
    `;
  }

  function openDetail(ipId) {
    const ip = state.data.ips.find((x) => x.ip === ipId);
    if (!ip) return;

    state.selectedIpId = ipId;
    state.cgSearch = "";
    document.getElementById("detail-cg-search").value = "";

    document.getElementById("summary-view").hidden = true;
    document.getElementById("detail-view").hidden = false;
    window.scrollTo({ top: 0, behavior: "instant" });

    const reg = ip.regression || {};
    const cov = ip.coverage || {};
    const repo = (state.data.project && state.data.project.repo) || "chipsalliance/caliptra-ss";

    document.getElementById("detail-title").innerHTML =
      `${esc(ip.ip.toUpperCase())} Simulation Results ${statusBadge(ip)}`;

    const shaHtml = ip.commit_sha
      ? `<a href="https://github.com/${esc(repo)}/commit/${esc(ip.commit_sha)}" target="_blank" rel="noopener noreferrer"><code>${esc(ip.commit_sha.slice(0, 10))}</code></a>`
      : "<code>N/A</code>";

    const waiverHtml = ip.waiver_sha256
      ? `<br><strong>Waivers:</strong> <code>${esc(ip.waiver_file || "")}</code> (SHA-256: <code>${esc(ip.waiver_sha256.slice(0, 16))}...</code>)`
      : "";

    document.getElementById("detail-meta").innerHTML =
      `<strong>DUT:</strong> <code>${esc(ip.dut || ip.ip)}</code> &nbsp;|&nbsp; ` +
      `<strong>Flow:</strong> <code>${esc(ip.flow || "—")}</code> &nbsp;|&nbsp; ` +
      `<strong>Stage:</strong> <code>${esc(ip.stage || "—")}</code> &nbsp;|&nbsp; ` +
      `<strong>Simulator:</strong> <code>${esc(ip.simulator || "N/A")}</code><br>` +
      `<strong>Timestamp:</strong> ${esc(fmtTimestamp(ip.timestamp_utc))} &nbsp;|&nbsp; ` +
      `<strong>Revision:</strong> ${shaHtml} &nbsp;|&nbsp; ` +
      `<strong>Branch:</strong> <code>${esc(ip.branch || "main")}</code>` +
      waiverHtml;

    const links = ip.links || {};
    const linkPairs = [
      ["dv_report", "DVSim Report"],
      ["cov_report", "Coverage Report / Coverview"],
      ["testplan", "Testplan Document"],
      ["upstream_baseline", "OpenTitan Upstream Report"],
    ].filter(([k]) => Boolean(links[k]));

    document.getElementById("detail-links").innerHTML = linkPairs
      .map(([k, label]) => `<a href="${esc(links[k])}" target="_blank" rel="noopener noreferrer">${esc(label)} &#8599;</a>`)
      .join("");

    // 1. Coverage Results table (exact OpenTitan single-row breakdown)
    document.getElementById("detail-cov-table-wrap").innerHTML = `
      <table class="ot-table">
        <thead>
          <tr>
            <th>Line</th>
            <th>Branch</th>
            <th>Cond</th>
            <th>Toggle</th>
            <th>FSM</th>
            <th>Code Avg</th>
            <th>Assert</th>
            <th>Func</th>
            <th>Total</th>
          </tr>
        </thead>
        <tbody>
          <tr>
            <td class="${otColorClass(cov.line_pct)}">${fmtPct(cov.line_pct)}</td>
            <td class="${otColorClass(cov.branch_pct)}">${fmtPct(cov.branch_pct)}</td>
            <td class="${otColorClass(cov.cond_pct)}">${fmtPct(cov.cond_pct)}</td>
            <td class="${otColorClass(cov.toggle_pct)}">${fmtPct(cov.toggle_pct)}</td>
            <td class="${otColorClass(cov.fsm_pct)}">${fmtPct(cov.fsm_pct)}</td>
            <td class="${otColorClass(cov.code_avg_pct)}">${fmtPct(cov.code_avg_pct)}</td>
            <td class="${otColorClass(cov.assert_pct)}">${fmtPct(cov.assert_pct)}</td>
            <td class="${otColorClass(cov.functional_pct)}">${fmtPct(cov.functional_pct)}</td>
            <td class="${otColorClass(cov.total_pct)}">${fmtPct(cov.total_pct)}</td>
          </tr>
        </tbody>
      </table>
    `;

    // 2. DUT Sub-Hierarchy table
    const subs = ip.submodules || [];
    const hierSection = document.getElementById("detail-hier-section");
    if (subs.length) {
      hierSection.hidden = false;
      document.getElementById("detail-hier-table-wrap").innerHTML = `
        <table class="ot-table">
          <thead>
            <tr>
              <th class="col-name">Instance</th>
              <th>Score</th>
              <th>Line</th>
              <th>Branch</th>
              <th>Cond</th>
              <th>Toggle</th>
              <th>FSM</th>
              <th>Assert</th>
            </tr>
          </thead>
          <tbody>
            ${subs
              .map((s) => {
                const pad = 12 + (s.depth || 0) * 16;
                const prefix = s.depth > 0 ? "└ " : "";
                return `
                  <tr>
                    <td class="col-name" style="padding-left:${pad}px"><code>${prefix}${esc(s.name)}</code></td>
                    <td class="${otColorClass(s.score_pct)}">${fmtPct(s.score_pct)}</td>
                    <td class="${otColorClass(s.line_pct)}">${fmtPct(s.line_pct)}</td>
                    <td class="${otColorClass(s.branch_pct)}">${fmtPct(s.branch_pct)}</td>
                    <td class="${otColorClass(s.cond_pct)}">${fmtPct(s.cond_pct)}</td>
                    <td class="${otColorClass(s.toggle_pct)}">${fmtPct(s.toggle_pct)}</td>
                    <td class="${otColorClass(s.fsm_pct)}">${fmtPct(s.fsm_pct)}</td>
                    <td class="${otColorClass(s.assert_pct)}">${fmtPct(s.assert_pct)}</td>
                  </tr>
                `;
              })
              .join("")}
          </tbody>
        </table>
      `;
    } else {
      hierSection.hidden = true;
    }

    // 3. Test Results table (exact OpenTitan Test Results layout)
    const tests = reg.tests || [];
    const testsWrap = document.getElementById("detail-tests-table-wrap");
    if (tests.length) {
      testsWrap.innerHTML = `
        <table class="ot-table">
          <thead>
            <tr>
              <th class="col-name">Name</th>
              <th>Passing</th>
              <th>Total</th>
              <th>Pass Rate</th>
              <th>Graded Cov Incr</th>
              <th>Avg Sim Time (us)</th>
              <th>Max Sim Time (us)</th>
            </tr>
          </thead>
          <tbody>
            ${tests
              .map((t) => {
                const incr = typeof t.graded_incr_pct === "number" && t.graded_incr_pct > 0 ? `+${t.graded_incr_pct.toFixed(2)} %` : "--";
                return `
                  <tr>
                    <td class="col-name"><code>${esc(t.name)}</code></td>
                    <td>${fmtInt(t.passed)}</td>
                    <td>${fmtInt(t.total)}</td>
                    <td class="${otColorClass(t.pass_rate_pct)}">${fmtPct(t.pass_rate_pct)}</td>
                    <td>${incr}</td>
                    <td>${typeof t.avg_sim_us === "number" ? t.avg_sim_us.toFixed(1) : "--"}</td>
                    <td>${typeof t.max_sim_us === "number" ? t.max_sim_us.toFixed(1) : "--"}</td>
                  </tr>
                `;
              })
              .join("")}
          </tbody>
          <tfoot>
            <tr>
              <td class="col-name">TOTAL (${tests.length} tests)</td>
              <td>${fmtInt(reg.tests_passed)}</td>
              <td>${fmtInt(reg.tests_total)}</td>
              <td class="${otColorClass(reg.pass_rate_pct)}">${fmtPct(reg.pass_rate_pct)}</td>
              <td>--</td>
              <td>--</td>
              <td>--</td>
            </tr>
          </tfoot>
        </table>
      `;
    } else {
      const hasTot = typeof reg.tests_total === "number" && reg.tests_total > 0;
      testsWrap.innerHTML = `
        <table class="ot-table">
          <thead>
            <tr>
              <th class="col-name">Summary</th>
              <th>Passing</th>
              <th>Total</th>
              <th>Pass Rate</th>
            </tr>
          </thead>
          <tbody>
            <tr>
              <td class="col-name">TOTAL${reg.unique_tests ? ` (${reg.unique_tests} unique test targets)` : ""}</td>
              <td>${hasTot ? fmtInt(reg.tests_passed) : "--"}</td>
              <td>${hasTot ? fmtInt(reg.tests_total) : "--"}</td>
              <td class="${otColorClass(reg.pass_rate_pct)}">${fmtPct(reg.pass_rate_pct)}</td>
            </tr>
          </tbody>
        </table>
      `;
    }

    // 4. Functional Covergroups
    renderCovergroupsTable(ip);

    // 5. Nightly Trend
    const trendSec = document.getElementById("detail-trend-section");
    if (ip.history && ip.history.length >= 2) {
      trendSec.hidden = false;
      document.getElementById("detail-trend-wrap").innerHTML = renderTrendSvg(ip.history);
    } else {
      trendSec.hidden = true;
    }

    // 6. List of Failures (mirrors OpenTitan Failure Buckets)
    const failingTests = tests.filter((t) => t.passed < t.total);
    const totalFails = (reg.tests_total || 0) - (reg.tests_passed || 0);
    const failBox = document.getElementById("detail-failures-box");
    if (totalFails <= 0 && ip.status !== "FAIL") {
      failBox.innerHTML = `<div class="failures-none">${ip.status === "NO_RUN" ? "No regression run recorded yet." : "No failures! (100.00 % passing)"}</div>`;
    } else if (failingTests.length) {
      failBox.innerHTML =
        `<strong>${totalFails} failing seed(s) across ${failingTests.length} test target(s):</strong><ul>` +
        failingTests
          .map((t) => `<li><code>${esc(t.name)}</code>: ${t.total - t.passed} / ${t.total} failed (${fmtPct(t.pass_rate_pct)} passing)</li>`)
          .join("") +
        `</ul>`;
    } else {
      failBox.innerHTML = `<strong>${totalFails} failing seed(s)</strong> out of ${fmtInt(reg.tests_total)} total runs (pass rate: ${fmtPct(reg.pass_rate_pct)}).`;
    }

    // Notes
    const notesEl = document.getElementById("detail-notes-section");
    if (ip.notes) {
      notesEl.hidden = false;
      notesEl.innerHTML = `<strong>Notes:</strong> ${esc(ip.notes)}`;
    } else {
      notesEl.hidden = true;
    }
  }

  function closeDetail() {
    state.selectedIpId = null;
    document.getElementById("detail-view").hidden = true;
    document.getElementById("summary-view").hidden = false;
    window.scrollTo({ top: 0, behavior: "instant" });
  }

  /* ---------- CSV Export ---------- */

  function exportCsv() {
    const ips = getFilteredIps();
    const cols = [
      "name", "dut", "flow", "stage", "data_quality",
      "passing", "total", "pass_rate_pct",
      "line_pct", "branch_pct", "cond_pct", "toggle_pct", "fsm_pct",
      "code_avg_pct", "assert_pct", "functional_pct", "total_pct"
    ];
    const rows = [cols.join(",")];
    ips.forEach((ip) => {
      const reg = ip.regression || {};
      const cov = ip.coverage || {};
      const vals = [
        ip.ip, ip.dut, ip.flow, ip.stage, ip.data_quality,
        reg.tests_passed, reg.tests_total, reg.pass_rate_pct,
        cov.line_pct, cov.branch_pct, cov.cond_pct, cov.toggle_pct, cov.fsm_pct,
        cov.code_avg_pct, cov.assert_pct, cov.functional_pct, cov.total_pct
      ].map((v) => {
        const s = v === null || v === undefined ? "" : String(v);
        return /[,"\n]/.test(s) ? `"${s.replace(/"/g, '""')}"` : s;
      });
      rows.push(vals.join(","));
    });
    const blob = new Blob([rows.join("\n") + "\n"], { type: "text/csv;charset=utf-8" });
    const url = URL.createObjectURL(blob);
    const a = document.createElement("a");
    a.href = url;
    a.download = "caliptra_ss_sim_results.csv";
    document.body.appendChild(a);
    a.click();
    a.remove();
    URL.revokeObjectURL(url);
  }

  /* ---------- Event Wiring ---------- */

  function resetFilters() {
    state.search = "";
    state.category = "all";
    document.getElementById("ip-search").value = "";
    document.getElementById("category-select").value = "all";
    renderSummary();
  }

  function wireEvents() {
    document.getElementById("ip-search").addEventListener("input", (e) => {
      state.search = e.target.value;
      renderSummary();
    });

    document.getElementById("category-select").addEventListener("change", (e) => {
      state.category = e.target.value;
      renderSummary();
    });

    document.getElementById("compact-toggle").addEventListener("change", (e) => {
      state.compact = e.target.checked;
      renderSummary();
    });

    document.querySelectorAll("#summary-table thead th.sortable").forEach((th) => {
      th.addEventListener("click", () => {
        const key = th.dataset.sort;
        if (state.sortKey === key) {
          state.sortDir = state.sortDir === "asc" ? "desc" : "asc";
        } else {
          state.sortKey = key;
          state.sortDir = key === "display_name" ? "asc" : "desc";
        }
        renderSummary();
      });
    });

    document.getElementById("back-to-summary-btn").addEventListener("click", closeDetail);

    document.getElementById("detail-cg-search").addEventListener("input", (e) => {
      state.cgSearch = e.target.value;
      const ip = state.data.ips.find((x) => x.ip === state.selectedIpId);
      if (ip) renderCovergroupsTable(ip);
    });

    document.getElementById("export-csv-btn").addEventListener("click", exportCsv);

    document.getElementById("json-file-input").addEventListener("change", (e) => {
      const file = e.target.files?.[0];
      if (!file) return;
      const reader = new FileReader();
      reader.onload = () => {
        try {
          const parsed = JSON.parse(String(reader.result));
          if (!Array.isArray(parsed.ips)) throw new Error("Missing top-level 'ips' array");
          state.data = parsed;
          closeDetail();
          renderSummary();
        } catch (err) {
          alert("Could not load dashboard JSON: " + err.message);
        }
      };
      reader.readAsText(file);
    });

    document.addEventListener("keydown", (e) => {
      if (e.key === "Escape" && state.selectedIpId) closeDetail();
    });
  }

  async function init() {
    wireEvents();
    const embedded = document.getElementById("embedded-dashboard-data");
    if (embedded && embedded.textContent.trim()) {
      state.data = JSON.parse(embedded.textContent);
      renderSummary();
      return;
    }
    try {
      const res = await fetch("dashboard_data.json");
      if (!res.ok) throw new Error(`HTTP ${res.status}`);
      state.data = await res.json();
      renderSummary();
    } catch (err) {
      document.getElementById("report-meta").textContent =
        "No embedded data found. Use 'Load JSON' to open dashboard_data.json.";
    }
  }

  init();
})();

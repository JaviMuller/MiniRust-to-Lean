#!/usr/bin/env python3
"""Run the Lean interpreter on every exported suite and write docs/COVERAGE.md (+ docs/coverage.json).

  python3 -I scripts/coverage_report.py            # runs `lake exe minirust-lean test` per suite
  python3 -I scripts/coverage_report.py --no-run   # only rebuild the report from build/results-*.json
  python3 -I scripts/coverage_report.py --timeout 300 --fuel 100000000

Each suite runs with the same number of parallel jobs as its `minirun` reference run
(`reference_jobs` in the manifest), so that the two wall times are comparable.

A suite is included once tests/<suite>/manifest.json exists. Columns (CLAUDE.md, "Report"):
translation coverage (minimize), minirun = suite expectation, interp = minirun (agreement, the main
metric), interp = suite expectation, counts per category, and the total wall time of interp
against minirun (each test's process, start to exit, on the tests both ran).
"""

from __future__ import annotations

import argparse
import collections
import json
import os
import subprocess
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
SUITES = ["minirust", "minitest", "miri", "rustc-ui", "rustc-mir-opt", "miri-test-libstd"]
CATS = ["agree", "disagree", "nondeterministic", "no-reference", "out-of-fuel", "timeout", "import-error", "skipped",
        "not-translated"]


def pct(a: int, b: int) -> str:
    return f"{a}/{b} ({100 * a / b:.1f}%)" if b else "—"


def feature_filter_section(rows: list[dict]) -> list[str]:
    """The feature filter (scripts/feature_filter.py, docs/FEATURES.md) beside minimize: how many
    tests reach an unsupported feature, and where the filter and minimize disagree."""
    sys.path.insert(0, str(REPO / "scripts"))
    import feature_filter as ff
    catalog = ff.load_catalog()
    out = ["", "## Feature filter", "",
           "`scripts/feature_filter.py` classifies every test by the features it reaches "
           "(`tools/mir-census`, independent of minimize; catalog and per-feature impact in "
           "[FEATURES.md](FEATURES.md)). *Pass, not translated* and *filtered, translated* are "
           "disagreements between the filter and minimize: a problem in one of the two tools. "
           "Agreement here is `interp` = `minirun` among the tests that pass the filter and were "
           "translated.", "",
           "| Suite | Census | Filtered | Pass | Pass, not translated | Filtered, translated | "
           "Census error | Agreement on pass | Top blockers (tests, sole blocker) |",
           "| --- " * 9 + "|"]
    for r in rows:
        data = ff.load_suite(r["suite"], catalog)
        if data is None:
            continue
        res = {x["id"]: x for x in json.loads(
            (REPO / "build" / f"results-{r['suite']}.json").read_text())}
        st = collections.Counter(x["filter"]["status"] for x in data)
        pn = sum(1 for x in data if x["filter"]["status"] == "pass" and x["translation"] != "ok")
        ft = sum(1 for x in data if x["filter"]["status"] == "filtered" and x["translation"] == "ok")
        pt = [x for x in data if x["filter"]["status"] == "pass" and x["translation"] == "ok"]
        ag = sum(1 for x in pt if res.get(x["id"], {}).get("category") == "agree")
        blk = collections.Counter(f for x in data for f in x["filter"]["unsupported"])
        sole = collections.Counter(x["filter"]["unsupported"][0] for x in data
                                   if len(x["filter"]["unsupported"]) == 1)
        top = ", ".join(f"`{f}` {n} ({sole[f]})" for f, n in blk.most_common(4))
        out.append(f"| {r['suite']} | {len(data)} | {st['filtered']} | {st['pass']} | {pn} | {ft} | "
                   f"{st['error']} | {pct(ag, len(pt))} | {top} |")
    return out


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--no-run", action="store_true")
    ap.add_argument("--timeout", type=int, default=120, help="seconds per test")
    ap.add_argument("--fuel", type=int, help="fuel per test (default: the runner's)")
    args = ap.parse_args()
    run = not args.no_run
    rows, details = [], {}
    for suite in SUITES:
        manifest = REPO / "tests" / suite / "manifest.json"
        if not manifest.exists():
            continue
        out = REPO / "build" / f"results-{suite}.json"
        jobs = json.loads(manifest.read_text()).get("reference_jobs") or os.cpu_count() or 1
        if run:
            cmd = ["lake", "exe", "minirust-lean", "test", str(manifest), "--out", str(out),
                   "--jobs", str(jobs), "--timeout", str(args.timeout)]
            if args.fuel:
                cmd += ["--fuel", str(args.fuel)]
            subprocess.run(cmd, cwd=REPO, check=True, stdout=subprocess.DEVNULL)
        results = json.loads(out.read_text())
        total = len(results)
        cats = collections.Counter(r["category"] for r in results)
        # Translation coverage from the manifest: among the cases given to minimize (not skipped
        # before translation), those it translated.
        mtests = json.loads(manifest.read_text())["tests"]
        attempted = sum(1 for t in mtests if t.get("translation") != "skipped")
        translated = sum(1 for t in mtests if t.get("translation") == "ok")
        minirun_ok = sum(1 for r in results if r.get("minirun_matches_suite") is True)
        minirun_known = sum(1 for r in results if r.get("minirun_matches_suite") is not None)
        interp_suite = sum(1 for r in results if r.get("interp_matches_suite") is True)
        # Wall time on the tests that both interp and minirun ran (not skipped, translated,
        # imported and run).
        both = [r for r in results if r.get("wall_ms") and r.get("reference_time_ms") is not None]
        time_ms = sum(r["wall_ms"] for r in both)
        ref_time_ms = sum(r["reference_time_ms"] for r in both)
        run_ms = sum(r.get("time_ms", 0) for r in both)
        rows.append({
            "suite": suite, "total": total, "attempted": attempted, "translated": translated,
            "minirun_matches_suite": minirun_ok, "minirun_compared": minirun_known,
            "agree": cats["agree"], "interp_matches_suite": interp_suite,
            "categories": {c: cats[c] for c in CATS}, "jobs": jobs, "timed_tests": len(both),
            "interp_time_ms": time_ms, "interp_run_ms": run_ms, "minirun_time_ms": ref_time_ms,
        })
        # From the manifest: why minimize failed, and why minirun differs from the suite.
        tests = mtests
        causes = collections.Counter(t.get("translation_cause", "(no cause recorded)") for t in tests
                                     if t.get("translation") == "failed")
        mismatches = collections.Counter(t["mismatch_class"] for t in tests if t.get("mismatch_class"))
        nondet_ok = sum(1 for r in results if r["category"] == "agree"
                        and r.get("detail") == "matches another of minirun's runs")
        details[suite] = {
            "disagree": [(r["id"], r["detail"]) for r in results if r["category"] == "disagree"],
            "no_reference": [(r["id"], r["outcome"], r.get("interp_matches_suite"))
                             for r in results if r["category"] == "no-reference"],
            "import_error": [(r["id"], r.get("detail", "")) for r in results
                             if r["category"] == "import-error"],
            "translation_causes": causes.most_common(),
            "minirun_mismatch_classes": mismatches.most_common(),
            "agree_with_another_minirun_run": nondet_ok,
            "timeout": [r["id"] for r in results if r["category"] == "timeout"],
            "out_of_fuel": [r["id"] for r in results if r["category"] == "out-of-fuel"],
            "slowest": sorted(((r["wall_ms"], r.get("reference_time_ms"), r["id"]) for r in both),
                              reverse=True)[:5],
        }

    lines = ["# Coverage", "",
             "_Generated by `scripts/coverage_report.py` from `lake exe minirust-lean test`; do not edit._", "",
             "Translated: among the cases given to minimize (cases skipped before translation, e.g. by a "
             "target gate, are not). Agreement = `interp` matches `minirun` on outcome, UB message and "
             "stdout, among translated tests. "
             "`minirun` = suite: how MiniRust itself does against the suite's own expectation.", "",
             "| Suite | Cases | Translated by minimize | minirun = suite | interp = minirun (agreement) | "
             "interp = suite | " + " | ".join(CATS) + " | interp time | interp import+run | minirun time |",
             "| --- " * (9 + len(CATS)) + "|"]
    for r in rows:
        lines.append(
            f"| {r['suite']} | {r['total']} | {pct(r['translated'], r['attempted'])} | "
            f"{pct(r['minirun_matches_suite'], r['minirun_compared'])} | {pct(r['agree'], r['translated'])} | "
            f"{pct(r['interp_matches_suite'], r['translated'])} | "
            + " | ".join(str(r["categories"][c]) for c in CATS)
            + f" | {r['interp_time_ms'] / 1000:.1f} s | {r['interp_run_ms'] / 1000:.1f} s"
            f" | {r['minirun_time_ms'] / 1000:.1f} s |")
    lines.append("")
    lines.append("Times: sum of per-test process wall times (start to exit, JSON import included) over "
                 "the tests both interpreters ran, with the same number of parallel jobs as the "
                 "minirun reference run. *interp import+run* excludes the Lean process start-up (about 20 ms per "
                 "test; minirun starts in about 1 ms): "
                 + ", ".join(f"{r['suite']} {r['timed_tests']} tests, {r['jobs']} jobs" for r in rows) + ".")
    lines += feature_filter_section(rows)
    for suite, d in details.items():
        lines += ["", f"## {suite}", "", "Disagreements:" if d["disagree"] else "Disagreements: none."]
        for tid, detail in d["disagree"]:
            lines.append(f"- `{tid}`: {detail}")
        if d["no_reference"]:
            ok = sum(1 for _, _, m in d["no_reference"] if m)
            lines += ["", f"No reference (minirun crashed or timed out; interp compared with the suite only, "
                          f"{ok}/{len(d['no_reference'])} match):", ""]
            for tid, out, m in d["no_reference"]:
                lines.append(f"- `{tid}`: interp {out}, " + ("= suite" if m else "≠ suite"))
        if d["import_error"]:
            lines += ["", "Import errors:", ""]
            for tid, detail in d["import_error"]:
                lines.append(f"- `{tid}`: {detail}")
        if d["agree_with_another_minirun_run"]:
            lines += ["", f"Agree with another of minirun's runs (not its first): "
                          f"{d['agree_with_another_minirun_run']}."]
        if d["minirun_mismatch_classes"]:
            lines += ["", "minirun ≠ suite, by reason (the exporter's `mismatch_class`):", ""]
            for why, n in d["minirun_mismatch_classes"]:
                lines.append(f"- {n} × {why}")
        if d["translation_causes"]:
            n_causes = len(d["translation_causes"])
            lines += ["", f"Not translated by minimize, top causes ({n_causes} distinct; all in "
                          "`docs/coverage.json`):", ""]
            for why, n in d["translation_causes"][:25]:
                lines.append(f"- {n} × {why}")
        for cat, key in (("Timeouts", "timeout"), ("Out of fuel", "out_of_fuel")):
            if d[key]:
                lines += ["", f"{cat}: " + ", ".join(f"`{t}`" for t in d[key])]
        if d["slowest"]:
            lines += ["", "Slowest (interp / minirun wall time):", ""]
            for w, ref, tid in d["slowest"]:
                lines.append(f"- `{tid}`: {w} ms / {ref} ms")
    (REPO / "docs" / "COVERAGE.md").write_text("\n".join(lines) + "\n")
    (REPO / "docs" / "coverage.json").write_text(json.dumps({"suites": rows, "details": details}, indent=1) + "\n")
    print("\n".join(lines[:8 + len(rows)]))


if __name__ == "__main__":
    main()

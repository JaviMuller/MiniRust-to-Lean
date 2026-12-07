"""Feature filter: which tests use only features the pipeline supports? (docs/FEATURES.md)

For every test of the Rust-level suites, runs tools/mir-census with exactly the command the
suite's exporter gives `minimize` (same flags, sysroot, aux crates, environment), and stores
the census facts in `tests/<suite>/features.json`. The facts are mapped to the features of
`docs/features.toml` (first matching pattern wins); a test that reaches an unsupported feature
is *filtered*. The filter does not depend on `minimize`: comparing the two shows problems in
either tool (a test the filter passes but `minimize` rejects, or the reverse).

    python3 -I scripts/feature_filter.py [--suite S ...] [--filter X] [--jobs N] [--build]
    python3 -I scripts/feature_filter.py --report-only     # rewrite docs/FEATURES.md only

Writes `docs/FEATURES.md` (the catalog with each feature's impact per suite and the
filter-vs-minimize cross-check). `scripts/coverage_report.py` adds the summary to
docs/COVERAGE.md. tests/minitest has no Rust source (its programs are built in MiniRust
directly) and is not filtered.
"""

from __future__ import annotations

import argparse
import fnmatch
import json
import os
import subprocess
import sys
import time
import tomllib
from collections import Counter, defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import exportlib as xl  # noqa: E402
from exportlib import mr  # noqa: E402

REPO = xl.REPO
BUILD = xl.BUILD
CENSUS_DIR = REPO / "tools" / "mir-census"
CENSUS_TARGET = BUILD / "mir-census-target"
CENSUS = CENSUS_TARGET / "release" / "mir-census"
CATALOG = REPO / "docs" / "features.toml"
FEATURES_MD = REPO / "docs" / "FEATURES.md"
SUITES = ["minirust", "miri", "rustc-ui", "rustc-mir-opt", "miri-test-libstd"]


# ------------------------------------------------------------------- catalog ---

def load_catalog() -> list[dict]:
    with open(CATALOG, "rb") as f:
        feats = tomllib.load(f)["feature"]
    ids = [f["id"] for f in feats]
    assert len(ids) == len(set(ids)), "duplicate feature ids in docs/features.toml"
    for f in feats:
        assert f["status"] in ("supported", "unsupported"), f["id"]
        assert f["status"] == "supported" or f.get("cause"), f"{f['id']}: unsupported needs a cause"
    return feats


def feature_of(fact: str, catalog: list[dict]) -> str | None:
    for f in catalog:
        if any(fnmatch.fnmatchcase(fact, p) for p in f.get("facts", [])):
            return f["id"]
    return None


def classify(rec: dict, catalog: list[dict], cache: dict[str, str | None]) -> dict:
    """A test's census record → {"status": pass|filtered|error, "unsupported": [ids],
    "supported": [ids], "unclassified": [facts]}. An unclassified fact filters the test too
    (the catalog must say what it is)."""
    if "facts" not in rec:
        return {"status": "error", "unsupported": [], "supported": [], "unclassified": []}
    if rec.get("error"):
        return {**classify({k: v for k, v in rec.items() if k != "error"}, catalog, cache),
                "status": "error"}
    status = {f["id"]: f["status"] for f in catalog}
    sup, uns, unc = set(), set(), set()
    for fact in rec["facts"]:
        if fact not in cache:
            cache[fact] = feature_of(fact, catalog)
        fid = cache[fact]
        if fid is None:
            unc.add(fact)
        elif status[fid] == "supported":
            sup.add(fid)
        else:
            uns.add(fid)
    return {"status": "filtered" if uns or unc else "pass", "unsupported": sorted(uns),
            "supported": sorted(sup), "unclassified": sorted(unc)}


# -------------------------------------------------------------------- census ---

def build_census() -> None:
    env = dict(os.environ, RUSTUP_TOOLCHAIN=mr.toolchain(), CARGO_TARGET_DIR=str(CENSUS_TARGET))
    subprocess.run(["cargo", "build", "--release", "--manifest-path", str(CENSUS_DIR / "Cargo.toml")],
                   env=env, check=True)


def run_census(cmd: list[str], cwd: Path, env: dict[str, str], timeout: float = 300,
               memory_gib: float = 8) -> dict:
    """The census on a `minimize` command line (its binary and `--minimize-*` flags replaced)."""
    args = [str(CENSUS)] + [a for a in cmd[1:] if not a.startswith("--minimize-")]
    t0 = time.monotonic()
    try:
        p = subprocess.run(args, cwd=cwd, env=env, capture_output=True, text=True, timeout=timeout,
                           preexec_fn=xl.limit_memory(memory_gib))
    except subprocess.TimeoutExpired:
        return {"error": f"census timed out after {timeout:.0f} s"}
    ms = round((time.monotonic() - t0) * 1000)
    try:
        d = json.loads(p.stdout)
    except json.JSONDecodeError:
        d = None
    if d is None:
        return {"error": xl.translation_cause(p.stderr) if p.stderr.strip()
                else f"census exit {p.returncode}", "ms": ms}
    facts = d["facts"]
    rec = {"facts": sorted(facts), "local": sorted(k for k, v in facts.items() if v["local"]),
           "at": {k: strip_generics(v["at"]) for k, v in facts.items()}, "functions": d["functions"], "ms": ms}
    if p.returncode != 0:
        # The census ran, but rustc rejects the program afterwards (late lints such as a denied
        # `dead_code`, reported after the analysis callback): the facts are kept, the test is an
        # error, as it would be in `minimize` once its translation got that far.
        rec["error"] = xl.translation_cause(p.stderr) if p.stderr.strip() else f"census exit {p.returncode}"
    return rec


def strip_generics(path: str) -> str:
    """`a::B::<T, U<V>>::f::<W>` → `a::B::f`: the function's path, without its instance's
    generic arguments (they make up most of the census file's size)."""
    out, depth = [], 0
    for ch in path:
        if ch == "<":
            depth += 1
        elif ch == ">" and depth:
            depth -= 1
        elif depth == 0:
            out.append(ch)
    return "".join(out).replace("::::", "::").removesuffix("::")


class CensusTranslate:
    """Stands in for `exportlib.translate` while an exporter's `export_one` runs: the exporter
    builds the `minimize` command (aux crates, flags, environment) as for an export, and the
    census runs it instead."""

    def __call__(self, c, cmd, cwd, env, json_path, out_dir, timeout, memory_gib):
        c["_census"] = run_census(cmd, cwd, env, max(timeout, 300), memory_gib)
        return c


def suite_runner(suite: str, env: dict[str, str]):
    """`(cases, one)`: the suite's manifest entries that were sent to `minimize`, and a function
    giving one entry's census record."""
    minimize = mr.TARGET / "release" / "minimize"
    manifest = json.loads((REPO / "tests" / suite / "manifest.json").read_text())["tests"]
    cases = [dict(e) for e in manifest if e.get("translation") in ("ok", "failed")]
    xl.translate = CensusTranslate()  # exporters call `xl.translate(...)` at run time
    if suite == "minirust":
        deps = mr.build_deps(minimize, env)
        tests = REPO / "tests" / "minirust" / "upstream"

        def one(c):
            out = BUILD / "census-out" / c["id"]
            out.mkdir(parents=True, exist_ok=True)
            cmd = [str(minimize), "--edition=2021", "--crate-type=bin", "--out-dir", str(out),
                   *deps, *c["rustc_flags"], str(REPO / c["source"])]
            return run_census(cmd, tests, env)
        return cases, one
    if suite == "miri":
        import export_miri_tests as ex

        def one(c):
            return ex.export_one(c, minimize, env, 120, 8).get("_census") or {"error": "not run"}
        return cases, one
    if suite in ("rustc-ui", "rustc-mir-opt"):
        import export_rustc_ui_tests as ui
        out = REPO / "tests" / suite

        def one(c):
            r = ui.export_one(c, minimize, env, 120, 8, out, suite)
            return r.get("_census") or {"error": r.get("translation_cause", "not run")}
        return cases, one
    if suite == "miri-test-libstd":
        import export_libstd_tests as ls
        dep_flags = ls.build_deps(minimize, env)

        def one(c):
            dst = ls.WORK / c["suite"] / "tests"
            name = "__minirust_" + __import__("re").sub(r"\W", "_", c["test_path"]) + ".rs"
            if not (dst / name).exists():
                return {"error": "root file missing: re-run scripts/export_libstd_tests.py"}
            out = BUILD / "census-out" / "libstd" / c["id"]
            out.mkdir(parents=True, exist_ok=True)
            cmd = [str(minimize), *ls.BASE_FLAGS, *dep_flags, "--out-dir", str(out), name]
            return run_census(cmd, dst, env)
        return cases, one
    raise SystemExit(f"unknown suite {suite}")


def census_suite(suite: str, jobs: int, flt: str | None) -> None:
    env = dict(mr.env_base(), MINIRUST_SYSROOT=str(mr.SYSROOT))
    cases, one = suite_runner(suite, env)
    if flt:
        cases = [c for c in cases if flt in c["id"]]
    path = REPO / "tests" / suite / "features.json"
    old = json.loads(path.read_text())["tests"] if path.exists() else {}
    print(f"{suite}: census of {len(cases)} tests", file=sys.stderr, flush=True)
    ckpt = xl.Checkpoint(BUILD / f"census-{suite}.jsonl", REPO / "tests" / suite, False, ("id",),
                         keep=False)
    recs = xl.run_parallel(cases, jobs, lambda c: {"id": c["id"], **one(c)}, ckpt, f"{suite} ")
    tests = dict(old) if flt else {}
    for r in recs:
        tests[r.pop("id")] = r
    write_census(path, tests)


def write_census(path: Path, tests: dict[str, dict]) -> None:
    """One line per test (compact, still diffable)."""
    head = json.dumps({"generated_at": mr.now(), "tool": "tools/mir-census",
                       "note": "census facts per test; classified with docs/features.toml by "
                               "scripts/feature_filter.py"})[:-1]
    body = ",\n".join(f" {json.dumps(k)}: {json.dumps(v, separators=(',', ':'))}"
                      for k, v in sorted(tests.items()))
    path.write_text(f'{head}, "tests": {{\n{body}\n}}}}\n')


# -------------------------------------------------------------------- report ---

def load_suite(suite: str, catalog: list[dict]) -> list[dict] | None:
    """Manifest entries joined with their classification (`filter`)."""
    fpath = REPO / "tests" / suite / "features.json"
    if not fpath.exists():
        return None
    census = json.loads(fpath.read_text())["tests"]
    manifest = json.loads((REPO / "tests" / suite / "manifest.json").read_text())["tests"]
    cache: dict[str, str | None] = {}
    rows = []
    for e in manifest:
        rec = census.get(e["id"])
        if rec is None:
            continue
        cl = classify(rec, catalog, cache)
        cl["error"] = rec.get("error")
        rows.append({"id": e["id"], "translation": e.get("translation"),
                     "cause": e.get("translation_cause"), "filter": cl,
                     "at": rec.get("at", {}), "facts": rec.get("facts", [])})
    return rows


def write_report(catalog: list[dict]) -> dict:
    data = {s: load_suite(s, catalog) for s in SUITES}
    data = {s: r for s, r in data.items() if r is not None}
    byid = {f["id"]: f for f in catalog}
    L = ["# Features: what the pipeline supports, and the tests each gap filters", "",
         "Generated by `python3 -I scripts/feature_filter.py` from `docs/features.toml` (the "
         "catalog: scope, cause, census facts) and `tests/<suite>/features.json` (the census of "
         "each test). Do not edit by hand; edit the catalog.", "",
         "**How the filter works.** `tools/mir-census` compiles each test with the command its "
         "exporter gives `minimize` (same MIR) and walks every function the program can reach "
         "from `main`, std included, recording the types, intrinsics, foreign functions, casts, "
         "projections, constants and terminators it uses. Each fact maps to the first catalog "
         "feature whose pattern matches. A test is **filtered** if it reaches an unsupported "
         "feature (or a fact the catalog does not classify). The census shares no code with "
         "`minimize` and lists every gap, where `minimize` stops at the first, so comparing the "
         "two finds problems in either tool.", "",
         "Causes: **spec** = MiniRust has no model of it; **minimize** = MiniRust can express it, "
         "the translator does not; **out-of-scope** = outside MiniRust by design (OS, FFI, "
         "target facilities); **census** = the census failed (a tool problem). The interpreter "
         "ports the whole spec, so no gap is the interpreter's.", ""]
    # summary per suite
    L += ["## Filter per suite", "",
          "| Suite | Sent to minimize | Census error | Filtered | Pass | Pass, translated | "
          "Pass, **not translated** | Filtered, **translated** |", "|---|---|---|---|---|---|---|---|"]
    summary = {}
    for s, rows in data.items():
        st = Counter(r["filter"]["status"] for r in rows)
        pt = sum(1 for r in rows if r["filter"]["status"] == "pass" and r["translation"] == "ok")
        pn = sum(1 for r in rows if r["filter"]["status"] == "pass" and r["translation"] != "ok")
        ft = sum(1 for r in rows if r["filter"]["status"] == "filtered" and r["translation"] == "ok")
        summary[s] = {"tests": len(rows), "error": st["error"], "filtered": st["filtered"],
                      "pass": st["pass"], "pass_translated": pt, "pass_not_translated": pn,
                      "filtered_translated": ft}
        L.append(f"| {s} | {len(rows)} | {st['error']} | {st['filtered']} | {st['pass']} | {pt} | "
                 f"{pn} | {ft} |")
    L += ["", "*Pass, not translated*: the catalog says supported but `minimize` failed: a "
          "`minimize` bug or a gap missing from the catalog. *Filtered, translated*: `minimize` "
          "translated a program the catalog says it cannot: the catalog (or the census) is too "
          "strict, or `minimize` mistranslates silently. Both are listed below.", ""]

    def impact(fid: str) -> tuple[dict[str, int], dict[str, int]]:
        anyn, only = {}, {}
        for s, rows in data.items():
            a = [r for r in rows if fid in r["filter"]["unsupported"]]
            anyn[s] = len(a)
            only[s] = sum(1 for r in a if len(r["filter"]["unsupported"]) == 1
                          and not r["filter"]["unclassified"])
        return anyn, only

    suites = list(data)
    hdr = " | ".join(suites)
    L += ["## Unsupported features", "",
          "Impact per suite: tests that reach the feature / tests for which it is the *only* "
          "unsupported feature (the tests that supporting it would unblock).", "",
          f"| Feature | Cause | {hdr} |", "|---|---|" + "---|" * len(suites)]
    unsupported = [f for f in catalog if f["status"] == "unsupported"]
    imp = {f["id"]: impact(f["id"]) for f in unsupported}
    unsupported.sort(key=lambda f: -sum(imp[f["id"]][0].values()))
    for f in unsupported:
        a, o = imp[f["id"]]
        cells = " | ".join(f"{a[s]} / {o[s]}" for s in suites)
        L.append(f"| [{f['title']}](#{f['id']}) | {f['cause']} | {cells} |")
    # Greedy unblock order: the features whose support would let the most filtered tests pass,
    # each step given the previous ones (all suites together).
    blocked = [set(r["filter"]["unsupported"]) | ({"(unclassified)"} if r["filter"]["unclassified"] else set())
               for rows in data.values() for r in rows if r["filter"]["status"] == "filtered"]
    fixed: set[str] = set()
    order = []
    while len(order) < 15:
        gain = Counter()
        for b in blocked:
            rest = b - fixed
            if rest:
                for fid in rest:
                    # a test is unblocked by `fid` once `fid` is its last remaining blocker
                    gain[fid] += 1 if len(rest) == 1 else 0
        # if no single feature finishes a test, take the one that appears most (it shrinks the most sets)
        pick = gain.most_common(1)[0] if gain and gain.most_common(1)[0][1] > 0 else None
        if pick is None:
            freq = Counter(fid for b in blocked for fid in b - fixed)
            if not freq:
                break
            pick = (freq.most_common(1)[0][0], 0)
        fixed.add(pick[0])
        done = sum(1 for b in blocked if not (b - fixed))
        order.append((pick[0], pick[1], done))
    L += ["", "## Unblock order", "",
          "Greedy: at each step the feature whose support lets the most filtered tests (all suites) "
          "pass, given the steps before. A step with 0 new tests is the most frequent remaining "
          "blocker (no single feature finishes a test there). The cumulative column is the work "
          "order's payoff.", "",
          "| Step | Feature | Cause | New tests | Cumulative |", "|---|---|---|---|---|"]
    for i, (fid, n, done) in enumerate(order, 1):
        L.append(f"| {i} | [{byid[fid]['title'] if fid in byid else fid}](#{fid}) | "
                 f"{byid[fid].get('cause', '') if fid in byid else ''} | {n} | {done} |")
    L += ["", "## Supported features", "", "Tests that use the feature, per suite.", "",
          f"| Feature | {hdr} |", "|---|" + "---|" * len(suites)]
    for f in catalog:
        if f["status"] != "supported":
            continue
        cells = " | ".join(str(sum(1 for r in data[s] if f["id"] in r["filter"]["supported"]))
                           for s in suites)
        L.append(f"| [{f['title']}](#{f['id']}) | {cells} |")
    L += ["", "## Catalog", "", "Every feature of `docs/features.toml`, supported first; the census "
          "facts that select it are in the catalog file.", ""]
    for f in sorted(catalog, key=lambda f: f["status"] != "supported"):
        L += [f'<a id="{f["id"]}"></a>', f"### {f['title']} (`{f['id']}`)", "",
              f"- **Status:** {f['status']}" + (f", cause **{f['cause']}**" if f.get("cause") else ""),
              f"- **Scope:** {f['scope']}"]
        if f["status"] == "supported":
            L.append("- **Provided by:** " + (
                f"our minimize patch `{f['provided_by']}` (`patches/minimize/`)"
                if f.get("provided_by") else "upstream minimize"))
        if f.get("detail"):
            L.append(f"- **Evidence:** {f['detail']}")
        L.append("")
    # unclassified facts
    unc = Counter()
    for rows in data.values():
        for r in rows:
            unc.update(r["filter"]["unclassified"])
    L += ["", "## Unclassified facts", ""]
    L += ([f"- `{k}`: {v} tests" for k, v in unc.most_common()] if unc
          else ["None: the catalog classifies every fact the census found."])
    # cross-check lists
    L += ["", "## Cross-check with minimize", ""]
    for s, rows in data.items():
        pn = [r for r in rows if r["filter"]["status"] == "pass" and r["translation"] != "ok"]
        ft = [r for r in rows if r["filter"]["status"] == "filtered" and r["translation"] == "ok"]
        er = [r for r in rows if r["filter"]["status"] == "error"]
        if not (pn or ft or er):
            continue
        L += [f"### {s}", ""]
        if pn:
            L += [f"**Pass, not translated ({len(pn)})**, by `minimize`'s cause:", ""]
            for cause, n in Counter(r["cause"] for r in pn).most_common():
                ex = [r["id"] for r in pn if r["cause"] == cause][:3]
                L.append(f"- {n} × {cause}: {', '.join(ex)}")
            L.append("")
        if ft:
            L += [f"**Filtered, translated ({len(ft)})**, by unsupported feature:", ""]
            c = Counter(fid for r in ft for fid in r["filter"]["unsupported"] or ["(unclassified)"])
            for fid, n in c.most_common():
                ex = [r for r in ft if fid in r["filter"]["unsupported"]][:3]
                facts = sorted({k for r in ex for k in r["facts"]
                                if feature_of(k, catalog) == fid})[:4]
                L.append(f"- {n} × `{fid}` (facts {', '.join(f'`{k}`' for k in facts)}): "
                         f"{', '.join(r['id'] for r in ex)}")
            L.append("")
        if er:
            same = sum(1 for r in er if r["translation"] != "ok"
                       and (r["cause"] or "").startswith(("rustc", "minimize")))
            L += [f"**Census errors ({len(er)})**, {same} of them also fail in `minimize` "
                  "(rustc rejects the program, a resource limit):", ""]
            for cause, n in Counter(r["filter"]["error"] for r in er).most_common(15):
                ex = [r["id"] for r in er if r["filter"]["error"] == cause][:2]
                L.append(f"- {n} × {cause}: {', '.join(ex)}")
            L.append("")
    FEATURES_MD.write_text("\n".join(L) + "\n")
    out = {"summary": summary,
           "unsupported": {f["id"]: {"cause": f["cause"], "any": imp[f["id"]][0],
                                     "only": imp[f["id"]][1]} for f in unsupported}}
    (REPO / "docs" / "features.json").write_text(json.dumps(out, indent=1) + "\n")
    return out


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--suite", action="append", choices=SUITES)
    ap.add_argument("--filter", help="only tests whose id contains this substring")
    ap.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 4) // 2))
    ap.add_argument("--build", action="store_true", help="(re)build tools/mir-census first")
    ap.add_argument("--report-only", action="store_true", help="only rewrite docs/FEATURES.md")
    args = ap.parse_args()
    catalog = load_catalog()
    if not args.report_only:
        if args.build or not CENSUS.exists():
            build_census()
        for s in args.suite or SUITES:
            census_suite(s, args.jobs, args.filter)
    out = write_report(catalog)
    for s, v in out["summary"].items():
        print(f"{s:18} {v}")


if __name__ == "__main__":
    main()

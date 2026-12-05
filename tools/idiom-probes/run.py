"""Idiom probes: which Rust idioms a VerificationGym translation may use reach a missing feature.

Each `probes/<name>.rs` is a small `main` that uses one idiom and checks it with `assert!`. For
each probe (docs/PLAN-VG-SUPPORT.md, A5):

1. **native**: compiled with the pinned nightly and run (a probe must pass natively);
2. **census**: `tools/mir-census`, classified with `docs/features.toml`; features provided by
   the minimize patches but not yet marked supported in the catalog (`PATCHED`, plan A6) are
   left out of the blockers;
3. **minimize** (the patched build of `scripts/export_minirust_tests.py`), **minirun** and
   **interp** (`minirust-lean run`) on the translated program.

Writes `tools/idiom-probes/results.json` and prints one line per probe. Needs the built census,
minimize, minirun and `lake build`; outputs go to `build/idiom-probes/`. Run it capped:

    MEM=12G SECS=3000 scripts/capped.sh python3 -I tools/idiom-probes/run.py [--filter S] [--jobs N]
"""

from __future__ import annotations

import argparse
import concurrent.futures as cf
import json
import os
import subprocess
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(REPO / "scripts"))
import feature_filter as ff  # noqa: E402

TOOLCHAIN = "nightly-2026-05-01"
EDITION = "2024"
# Provided by patches/minimize 11-13; docs/features.toml still lists them as unsupported until
# the catalog is updated (plan A6).
PATCHED = {"std-alloc", "mem-intrinsics", "hint-intrinsics", "bit-intrinsics", "miri-extern"}
CENSUS = REPO / "build/mir-census-target/release/mir-census"
MINIMIZE = REPO / "build/minirust-target/release/minimize"
MINIRUN = REPO / "build/minirust-target/release/minirun"
INTERP = REPO / ".lake/build/bin/minirust-lean"
OUT = REPO / "build/idiom-probes"


def tool_env() -> dict[str, str]:
    env = dict(os.environ, RUSTUP_TOOLCHAIN=TOOLCHAIN, MINIRUST_SYSROOT=str(REPO / "build/minirust-sysroot"))
    sysroot = subprocess.run(["rustc", "--print", "sysroot"], env=env, capture_output=True, text=True,
                             check=True).stdout.strip()
    env["LD_LIBRARY_PATH"] = sysroot + "/lib"
    return env


def last_line(s: str) -> str:
    lines = s.strip().splitlines()
    return lines[-1][:200] if lines else ""


def first_error(stderr: str) -> str:
    lines = [l for l in stderr.splitlines() if l.startswith(("error", "thread", "fatal"))]
    return (lines[0] if lines else stderr.strip()[-200:])[:200]


def probe(src: Path, env: dict, catalog: list) -> dict:
    out = OUT / src.stem
    out.mkdir(parents=True, exist_ok=True)
    rec: dict = {"name": src.stem}
    run = lambda cmd, **kw: subprocess.run([str(c) for c in cmd], capture_output=True, text=True,
                                           timeout=900, **kw)
    p = run(["rustc", f"--edition={EDITION}", "-o", out / "native", src], env=env)
    p = run([out / "native"]) if p.returncode == 0 else p
    rec["native"] = "ok" if p.returncode == 0 else "FAIL: " + first_error(p.stderr)
    base = [f"--edition={EDITION}", "--crate-type=bin", "--out-dir", out, src]
    p = run([CENSUS, *base], env=env)
    try:
        facts = json.loads(p.stdout)["facts"]
        cl = ff.classify({"facts": sorted(facts)}, catalog, {})
        rec["blockers"] = sorted(set(cl["unsupported"]) - PATCHED) + cl["unclassified"]
        rec["at"] = {k: v["at"] for k, v in sorted(facts.items())
                     if ff.feature_of(k, catalog) in rec["blockers"] or k in cl["unclassified"]}
    except (json.JSONDecodeError, KeyError):
        rec["census"] = "error: " + first_error(p.stderr)
    p = run([MINIMIZE, *base, "--minimize-dump=json"], env=env)
    if p.returncode != 0:
        rec["minimize"] = "FAIL: " + first_error(p.stderr)
        return rec
    rec["minimize"] = "ok"
    prog = out / "program.json"
    prog.write_text(p.stdout)
    p = run([MINIRUN, prog], env=env)
    rec["minirun"] = "stop" if p.returncode == 0 else last_line(p.stderr)
    p = run([INTERP, "run", prog])
    rec["interp"] = "stop" if p.returncode == 0 else last_line(p.stdout + p.stderr)
    return rec


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--filter", default="")
    ap.add_argument("--jobs", type=int, default=4)
    a = ap.parse_args()
    catalog = ff.load_catalog()
    env = tool_env()
    srcs = sorted(p for p in (HERE / "probes").glob("*.rs") if a.filter in p.stem)
    with cf.ThreadPoolExecutor(a.jobs) as ex:
        res = list(ex.map(lambda s: probe(s, env, catalog), srcs))
    path = HERE / "results.json"
    old = {r["name"]: r for r in json.loads(path.read_text())} if path.exists() and a.filter else {}
    old.update({r["name"]: r for r in res})
    # paths relative to the repository (closure names in the census carry the source path)
    path.write_text(json.dumps([old[k] for k in sorted(old)], indent=1).replace(f"{REPO}/", "") + "\n")
    for r in res:
        tail = (f"minirun {r['minirun']} | interp {r['interp']}" if r["minimize"] == "ok"
                else r["minimize"][:110])
        print(f"{r['name']:24} native {r['native'][:20]:6} | blockers {r.get('blockers', r.get('census'))} | {tail}")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Time every example proof, and every symbolic step in it (docs/PERFORMANCE.md).

Elaborates each file of `src/Examples/{Triples,Total,Slice,Heap}/` on its own with
`minirust.profileSteps` and records its wall time and its steps (`MINIRUST_EXEC` lines), then prints
the totals per file and per kind of step. An example is named by its stem in `Triples/`, `Dir/Stem`
elsewhere. Needs a finished `lake build`.

  MEM=15G SECS=14400 scripts/capped.sh python3 -I scripts/bench_proofs.py [NAME ...]
      [--jobs N] [--out F.json] [--compare A.json]

Run it on an otherwise idle machine. `--jobs` > 1 elaborates files in parallel, which slows each file
down (shared memory bandwidth), so compare only runs made with the same `--jobs`.
"""

from __future__ import annotations

import argparse
import collections
import json
import re
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
STEP = re.compile(r"MINIRUST_EXEC (\d+) ms, goal (\d+) nodes,(?: rss \d+ MB,)? step ([^,]*)")
DIRS = ["Triples", "Total", "Slice", "Heap"]


def file_name(f: Path) -> str:
    return f.stem if f.parent.name == "Triples" else f"{f.parent.name}/{f.stem}"


def run(f: Path, timeout: int) -> dict:
    t0 = time.monotonic()
    p = subprocess.run(["lake", "env", "lean", "-Dweak.minirust.profileSteps=true", str(f)],
                       cwd=ROOT, capture_output=True, text=True, timeout=timeout)
    wall = time.monotonic() - t0
    out = p.stdout + p.stderr
    steps = [{"ms": int(m[1]), "nodes": int(m[2]), "kind": m[3].strip()} for m in STEP.finditer(out)]
    errors = [l for l in out.splitlines() if ": error" in l]
    return {"file": file_name(f), "wall_s": round(wall, 1), "ok": p.returncode == 0 and not errors,
            "errors": errors[:5], "steps": steps}


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("files", nargs="*", help="example names (default: all)")
    ap.add_argument("--jobs", type=int, default=1, help="files elaborated in parallel")
    ap.add_argument("--timeout", type=int, default=3600, help="seconds per file")
    ap.add_argument("--out", help="save the numbers here (JSON)")
    ap.add_argument("--compare", metavar="A.json", help="print the times of an earlier run beside")
    a = ap.parse_args()
    files = [f for d in DIRS for f in sorted((ROOT / "src/Examples" / d).glob("*.lean"))]
    if a.files:
        files = [f for f in files if file_name(f) in a.files]
    with ThreadPoolExecutor(a.jobs) as ex:
        res = list(ex.map(lambda f: run(f, a.timeout), files))
    old = {}
    if a.compare:
        old = {r["file"]: r for r in json.loads(Path(a.compare).read_text())["files"]}
    print(f"{'file':22} {'wall s':>8} {'steps':>6} {'exec s':>8} {'max s':>6}  {'old wall':>8}")
    for r in sorted(res, key=lambda r: -r["wall_s"]):
        ex_s = sum(s["ms"] for s in r["steps"]) / 1000
        mx = max((s["ms"] for s in r["steps"]), default=0) / 1000
        o = old.get(r["file"])
        print(f"{r['file']:22} {r['wall_s']:8.1f} {len(r['steps']):6d} {ex_s:8.1f} {mx:6.1f}  "
              f"{(str(o['wall_s']) if o else ''):>8} {'' if r['ok'] else 'FAILED ' + str(r['errors'][:1])}")
    total = sum(r["wall_s"] for r in res)
    print(f"{'total':22} {total:8.1f}" + (f"  (old {sum(o['wall_s'] for o in old.values()):.1f})" if old else ""))
    kinds = collections.defaultdict(lambda: [0, 0, 0])
    for r in res:
        for s in r["steps"]:
            k = kinds[s["kind"][:32]]
            k[0] += s["ms"]
            k[1] += 1
            k[2] = max(k[2], s["ms"])
    print(f"\n{'step kind':32} {'total s':>8} {'count':>6} {'mean s':>7} {'max s':>6}")
    for name, (ms, n, mx) in sorted(kinds.items(), key=lambda kv: -kv[1][0])[:20]:
        print(f"{name:32} {ms/1000:8.1f} {n:6d} {ms/n/1000:7.2f} {mx/1000:6.1f}")
    if a.out:
        Path(a.out).write_text(json.dumps({"jobs": a.jobs, "files": res}, indent=1) + "\n")
    sys.exit(0 if all(r["ok"] for r in res) else 1)


if __name__ == "__main__":
    main()

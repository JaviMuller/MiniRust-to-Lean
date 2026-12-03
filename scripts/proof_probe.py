#!/usr/bin/env python3
"""Probe the proof layer on real test programs (plan step 6: what the proof side needs next).

For a sample of tests where `interp` agrees with `minirun`, generate a Lean theorem that the
program, under every oracle and fuel, ends with `minirun`'s outcome and stdout, and try to prove
it by symbolic execution alone (`minirust_init`, then `minirust_run`: steps until done, with
checkpoints), with `minirust.profileSteps`. Records per program: proved or not, wall time, the
steps by kind, and for a failure the first error (where symbolic execution got stuck). Nothing
here is part of the trusted base or of `lake build`; the files go to build/probe/.

  python3 -I scripts/proof_probe.py --results build/results-miri.json [...] [--per-suite 8]
      [--jobs 3] [--timeout 900] [--out build/probe/summary.json]

`--per-suite` programs from each suite, spread evenly by JSON size between the `--quantiles`
(default: the smaller half), skipping tests marked nondeterministic.
"""

from __future__ import annotations

import argparse
import collections
import json
import re
import shutil
import subprocess
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
PROBE = REPO / "build" / "probe"
STEP = re.compile(r"MINIRUST_EXEC (\d+) ms, goal (\d+) nodes, step ([^,\n]*)")


def lean_string(s: str) -> str:
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n") + '"'


def outcome_term(ref: dict) -> str | None:
    o = ref.get("outcome")
    if o == "stop":
        return ".term .MachineStop"
    if o == "abort":
        return ".term .Abort"
    if o == "memory_leak":
        return ".term .MemoryLeak"
    if o == "ub":
        return f".term (.Ub {lean_string(ref.get('ub_message') or '')})"
    return None


def write_probe(suite: str, t: dict, manifest_dir: Path) -> Path | None:
    ref = t["reference"]
    term = outcome_term(ref)
    if term is None:
        return None
    d = PROBE / suite / re.sub(r"[^\w.-]", "_", t["id"])
    shutil.rmtree(d, ignore_errors=True)
    d.mkdir(parents=True)
    shutil.copy(manifest_dir / t["json"], d / "p.json")
    (d / "Probe.lean").write_text(f"""import MiniRustLean.Proof.Tactic
import MiniRustLean.Frontend.Elab

namespace MiniRust.Probe
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

minirust_program prog from "p.json"

/-- {suite}/{t['id']}: the outcome and stdout `minirun` gives, for every fuel and oracle. -/
theorem probe (fuel : Nat) (o : Oracle) :
    PartialCorrect (fun r m => r = {term} ∧ m.stdout = {lean_string(ref.get('stdout') or '')})
      (interp BasicMemory () fuel prog o) := by
  refine partialCorrect_of_init ?_ fuel
  minirust_init
  minirust_run

end MiniRust.Probe
""")
    return d / "Probe.lean"


def run(f: Path, timeout: int) -> dict:
    t0 = time.monotonic()
    try:
        p = subprocess.run(["lake", "env", "lean", "-Dweak.minirust.profileSteps=true", str(f)],
                           cwd=REPO, capture_output=True, text=True, timeout=timeout)
        out, rc = p.stdout + p.stderr, p.returncode
    except subprocess.TimeoutExpired as e:
        out = (e.stdout or b"").decode(errors="replace") if isinstance(e.stdout, bytes) else (e.stdout or "")
        rc = None
    steps = [{"ms": int(m[1]), "nodes": int(m[2]), "kind": m[3].strip()} for m in STEP.finditer(out)]
    errors = [l for l in out.splitlines() if ": error" in l]
    first = ""
    if errors:
        i = out.find(errors[0])
        first = out[i:i + 1500]
    status = "timeout" if rc is None else ("proved" if rc == 0 and not errors else "failed")
    return {"status": status, "wall_s": round(time.monotonic() - t0, 1), "steps": steps,
            "error": first}


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--results", nargs="+", required=True)
    ap.add_argument("--per-suite", type=int, default=8)
    ap.add_argument("--quantiles", type=float, nargs=2, default=(0.0, 0.5), metavar=("LO", "HI"),
                    help="sample between these quantiles of program size (default 0 0.5)")
    ap.add_argument("--jobs", type=int, default=3)
    ap.add_argument("--timeout", type=int, default=900)
    ap.add_argument("--out", default=str(PROBE / "summary.json"))
    args = ap.parse_args()
    todo = []
    for rf in args.results:
        suite = Path(rf).stem.removeprefix("results-")
        mdir = REPO / "tests" / suite
        tests = {t["id"]: t for t in json.loads((mdir / "manifest.json").read_text())["tests"]}
        agree = [tests[r["id"]] for r in json.loads(Path(rf).read_text())
                 if r["category"] == "agree" and not tests[r["id"]].get("nondeterministic")
                 and tests[r["id"]].get("json")]
        agree.sort(key=lambda t: (mdir / t["json"]).stat().st_size)
        # Spread over the size quantiles asked for (default: the smaller half; the smallest are
        # often a trivial `main`).
        k = args.per_suite
        lo, hi = (int(q * len(agree)) for q in args.quantiles)
        half = agree[lo:max(lo + k, hi)]
        picks = [half[i * len(half) // k] for i in range(min(k, len(half)))]
        n = 0
        for t in picks:
            if n >= args.per_suite:
                break
            f = write_probe(suite, t, mdir)
            if f:
                todo.append((suite, t["id"], f, (mdir / t["json"]).stat().st_size))
                n += 1
    print(f"{len(todo)} probes", flush=True)
    with ThreadPoolExecutor(args.jobs) as ex:
        results = list(ex.map(lambda x: {"suite": x[0], "id": x[1], "json_bytes": x[3],
                                         **run(x[2], args.timeout)}, todo))
    Path(args.out).write_text(json.dumps(results, indent=1))
    kinds: collections.Counter = collections.Counter()
    for r in results:
        steps = r["steps"]
        slow = collections.Counter()
        for s in steps:
            slow[s["kind"]] += s["ms"]
            kinds[s["kind"]] += s["ms"]
        top = ", ".join(f"{k} {v / 1000:.0f}s" for k, v in slow.most_common(3))
        err = r["error"].splitlines()[0][-160:] if r["error"] else ""
        print(f"{r['status']:8} {r['wall_s']:7.1f}s {len(steps):5} steps {r['json_bytes'] // 1024:5} KiB "
              f"{r['suite']}/{r['id']}  [{top}] {err}")
    print("time by step kind (all probes):")
    for k, v in kinds.most_common(15):
        print(f"  {v / 1000:8.1f} s  {k}")


if __name__ == "__main__":
    main()

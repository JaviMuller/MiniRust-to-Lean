#!/usr/bin/env python3
"""Regression gate (docs/PERFORMANCE.md, "Rules"): compare two result files of
`lake exe minirust-lean test … --out F`, test by test.

  python3 -I scripts/compare_results.py docs/perf/baseline-minirust.json build/results-minirust.json

Fails (exit 1) if a test that was `agree` in the baseline is anything else now, or if a test
became `disagree`, `timeout` or `import-error`. That is a check per test id, not a comparison of
totals. Also prints the change in interp's import+run time.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

BAD = {"disagree", "timeout", "import-error"}


def load(p: str) -> dict[str, dict]:
    return {r["id"]: r for r in json.loads(Path(p).read_text())}


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("baseline", type=load, help="results to compare with")
    ap.add_argument("results", type=load, help="new results")
    args = ap.parse_args()
    base, new = args.baseline, args.results
    problems = []
    for tid, b in base.items():
        n = new.get(tid)
        if n is None:
            problems.append(f"{tid}: missing in the new results")
            continue
        if b["category"] == "agree" and n["category"] != "agree":
            problems.append(f"{tid}: agree -> {n['category']} ({n.get('detail', '')[:120]})")
        elif n["category"] in BAD and b["category"] != n["category"]:
            problems.append(f"{tid}: {b['category']} -> {n['category']} ({n.get('detail', '')[:120]})")
    gained = [t for t, n in new.items() if n["category"] == "agree" and base.get(t, {}).get("category") != "agree"]
    tb = sum(r.get("time_ms", 0) for r in base.values())
    tn = sum(r.get("time_ms", 0) for r in new.values())
    print(f"baseline: {sum(r['category'] == 'agree' for r in base.values())} agree; "
          f"new: {sum(r['category'] == 'agree' for r in new.values())} agree "
          f"(+{len(gained)} newly agreeing); interp import+run {tb} ms -> {tn} ms")
    for p in problems:
        print("REGRESSION", p)
    sys.exit(1 if problems else 0)


if __name__ == "__main__":
    main()

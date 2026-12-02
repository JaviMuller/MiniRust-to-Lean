#!/usr/bin/env python3
"""Which MiniRust constructs the exported test programs use (plan step 6, to rank proof work).

Walks the MiniRust JSON of every translated test of every exported suite (tests/*/manifest.json)
and counts, per construct, in how many programs it occurs: statements, terminators (intrinsics by
name), value expressions (operators by name), place expressions, and the types of locals (pointers
by kind). A program here is everything `minimize` emitted: the test's code and the standard
library code it reaches, which a proof about the program steps through as well.

  python3 -I scripts/construct_census.py [--only-agree build/results-<suite>.json ...] [--out F.json]

With `--only-agree`, only tests whose category in those runner results is `agree` are counted
(the programs `interp` already runs like `minirun`).
"""

from __future__ import annotations

import argparse
import collections
import json
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
SUITES = ["minirust", "minitest", "miri", "rustc-ui", "rustc-mir-opt"]


def tag(j) -> tuple[str, object]:
    """MiniRust's serde enums: `"Name"` or `{"Name": payload}`."""
    if isinstance(j, str):
        return j, None
    if isinstance(j, dict) and len(j) == 1:
        k, v = next(iter(j.items()))
        return k, v
    return "?", j


class Census:
    def __init__(self) -> None:
        self.seen: set[str] = set()

    def add(self, cat: str, name: str) -> None:
        self.seen.add(f"{cat}: {name}")

    def ty(self, j) -> None:
        k, v = tag(j)
        if k == "Ptr":
            pk, _ = tag(v)
            self.add("type", f"Ptr({pk})")
            return
        self.add("type", k)
        if k == "Tuple":
            for _, t in v["sized_fields"]:
                self.ty(t)
            if v.get("unsized_field"):
                self.ty(v["unsized_field"])
        elif k in ("Array", "Slice"):
            self.ty(v["elem"])
        elif k == "Union":
            for _, t in v["fields"]:
                self.ty(t)
        elif k == "Enum":
            for _, var in v["variants"]:
                self.ty(var["ty"])

    def place(self, j) -> None:
        k, v = tag(j)
        self.add("place", k)
        if k == "Deref":
            self.value(v["operand"])
        elif k in ("Field", "Downcast"):
            self.place(v["root"])
        elif k == "Index":
            self.place(v["root"])
            self.value(v["index"])

    def value(self, j) -> None:
        k, v = tag(j)
        if k == "UnOp":
            op, payload = tag(v["operator"])
            sub = tag(payload)[0] if payload is not None else None
            self.add("value", f"UnOp {op}" + (f" {sub}" if sub else ""))
            self.value(v["operand"])
            return
        if k == "BinOp":
            op, payload = tag(v["operator"])
            sub = tag(payload)[0] if payload is not None else None
            self.add("value", f"BinOp {op}" + (f" {sub}" if sub else ""))
            self.value(v["left"])
            self.value(v["right"])
            return
        if k == "Constant":
            ck, _ = tag(v[0])
            self.add("value", f"Constant {ck}")
            return
        self.add("value", k)
        if k == "Tuple":
            for e in v[0]:
                self.value(e)
        elif k == "Union":
            self.value(v["expr"])
        elif k == "Variant":
            self.value(v["data"])
        elif k == "GetDiscriminant":
            self.place(v["place"])
        elif k == "Load":
            self.place(v["source"])
        elif k == "AddrOf":
            self.place(v["target"])

    def statement(self, j) -> None:
        k, v = tag(j)
        self.add("statement", k)
        if k == "Assign":
            self.place(v["destination"])
            self.value(v["source"])
        elif k in ("PlaceMention", "Deinit"):
            self.place(v if k == "PlaceMention" else v["place"])
        elif k == "SetDiscriminant":
            self.place(v["destination"])
        elif k == "Validate":
            self.place(v["place"])

    def terminator(self, j) -> None:
        k, v = tag(j)
        if k == "Intrinsic":
            ik, _ = tag(v["intrinsic"])
            self.add("terminator", f"Intrinsic {ik}")
        else:
            self.add("terminator", k)
        if k == "Switch":
            self.value(v["value"])
        elif k == "Call":
            self.value(v["callee"])
            for a in v["arguments"]:
                ak, av = tag(a)
                self.add("argument", ak)
                (self.value if ak == "ByValue" else self.place)(av)
            self.place(v["ret"])
        elif k == "Intrinsic":
            for a in v["arguments"]:
                self.value(a)

    def program(self, p: dict) -> set[str]:
        self.seen = set()
        for _, f in p["functions"]:
            for _, t in f["locals"]:
                self.ty(t)
            for _, b in f["blocks"]:
                if b.get("kind") not in (None, "Regular"):
                    self.add("block", str(tag(b["kind"])[0]))
                for s in b["statements"]:
                    self.statement(s)
                self.terminator(b["terminator"])
        return self.seen


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--only-agree", nargs="*", default=[])
    ap.add_argument("--out")
    args = ap.parse_args()
    agree: set[tuple[str, str]] | None = None
    if args.only_agree:
        agree = set()
        for f in args.only_agree:
            suite = Path(f).stem.removeprefix("results-")
            agree |= {(suite, r["id"]) for r in json.loads(Path(f).read_text())
                      if r["category"] == "agree"}
    per_suite: dict[str, collections.Counter] = {}
    programs: dict[str, int] = {}
    c = Census()
    for suite in SUITES:
        m = REPO / "tests" / suite / "manifest.json"
        if not m.exists():
            continue
        cnt: collections.Counter = collections.Counter()
        n = 0
        for t in json.loads(m.read_text())["tests"]:
            if not t.get("json") or (agree is not None and (suite, t["id"]) not in agree):
                continue
            p = json.loads((m.parent / t["json"]).read_text())
            cnt.update(c.program(p))
            n += 1
        per_suite[suite], programs[suite] = cnt, n
    total = sum(per_suite.values(), collections.Counter())
    n_all = sum(programs.values())
    print(f"programs: {programs} (total {n_all})")
    print(f"{'construct':45} {'all':>6} " + " ".join(f"{s[:9]:>9}" for s in per_suite))
    for k, v in sorted(total.items(), key=lambda kv: (kv[0].split(':')[0], -kv[1])):
        print(f"{k[:45]:45} {100 * v / n_all:5.1f}% " +
              " ".join(f"{per_suite[s][k]:9}" for s in per_suite))
    if args.out:
        Path(args.out).write_text(json.dumps({"programs": programs,
                                              "counts": {s: dict(c) for s, c in per_suite.items()}},
                                             indent=1))


if __name__ == "__main__":
    main()

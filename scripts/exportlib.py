"""Shared machinery of the suite exporters (scripts/export_<suite>_tests.py), plan step 6.

Every suite is normalised into the manifest schema of tests/README.md (docs/DECISIONS.md,
2026-12-02). This module holds what the exporters of the wider corpora have in common:
  * `translate`: one `minimize --minimize-dump=json` run with a timeout and a memory limit,
    recording the JSON or a normalised `translation_cause`;
  * `add_references`: `minirun` on every translated program, run several times because it picks
    addresses and schedules at random (`reference`, `reference_alternatives`);
  * `Checkpoint`: translation results one line per case, so an interrupted export resumes.
The build, environment and `parse_outcome` come from export_minirust_tests.py (`mr`).
"""

from __future__ import annotations

import concurrent.futures as cf
import importlib.util
import json
import re
import resource
import subprocess
import sys
import threading
import time
from pathlib import Path
from typing import Callable

REPO = Path(__file__).resolve().parent.parent
BUILD = REPO / "build"
if "export_minirust_tests" in sys.modules:
    mr = sys.modules["export_minirust_tests"]
else:
    _spec = importlib.util.spec_from_file_location("export_minirust_tests",
                                                   REPO / "scripts" / "export_minirust_tests.py")
    mr = importlib.util.module_from_spec(_spec)
    sys.modules["export_minirust_tests"] = mr  # its dataclasses look the module up
    _spec.loader.exec_module(mr)


# ------------------------------------------------------------------ minimize ---

def translation_cause(err: str) -> str:
    """A short, normalised cause for a `minimize` failure, to rank MiniRust's gaps.

    `minimize` reports what it cannot translate as an ICE (`internal compiler error:
    minimize/src/<file>.rs:L:C: <message>`); the message is kept, without the numbers and type
    details that make every instance distinct (DefIds, layouts, MIR operands)."""
    m = re.search(r"internal compiler error: (?:\S+\.rs:\d+:\d+: )?([^\n]*)", err)
    if m:
        msg = m[1]
        for pat, repl in [
            (r"^unsupported Rust intrinsic `(\w+)`.*", r"unsupported intrinsic `\1`"),
            (r"^cannot call foreign function (\S+).*", r"foreign function `\1`"),
            (r"^(?:cells_in_sized_ty: )?TyKind not supported: (\w+).*", r"type not supported: \1"),
            (r"^NonDivergingIntrinsic not supported: (\w+).*", r"MIR intrinsic not supported: \1"),
            (r"^Invalid aggregate type: (\w+)\((\w+).*", r"invalid aggregate type: \1(\2)"),
            (r"^encountered unimplemented unsized type: .*", "unsized type not supported"),
            (r"^rvalue not supported: (\w+).*", r"rvalue not supported: \1"),
            (r"^can't type-check body of.*", "rustc: can't type-check body"),
            (r"^\S+/compiler/(\w+)/\S+: (.*)", r"rustc ICE in \1: \2"),
        ]:
            msg, n = re.subn(pat, repl, msg)
            if n:
                break
        return msg[:100]
    m = re.search(r"thread 'rustc' \(\d+\) panicked at (?:\S+/)?([\w.]+\.rs):\d+:\d+:\n([^\n]*)", err)
    if m:
        return f"minimize panic in {m[1]}: {m[2][:80]}"
    m = re.search(r"^error(?:\[\w+\])?: ([^\n]*)", err, re.M)
    if m:
        return f"rustc error: {re.sub(r'`[^`]*`', '`…`', m[1])[:90]}"
    return err.strip().splitlines()[-1][:100] if err.strip() else "unknown"


def limit_memory(gib: float):
    """A `preexec_fn` capping the child's address space: a few tests (e.g. Miri's
    `fail/type-too-large`) make rustc allocate until the machine runs out of memory."""
    def set_limit() -> None:
        n = int(gib * 2**30)
        resource.setrlimit(resource.RLIMIT_AS, (n, n))
    return set_limit


def check_memory(jobs: int, memory_gib: float) -> None:
    """Stop if `jobs` minimize processes at their limit (`--minimize-memory`) do not fit in the memory
    cap of this run (`scripts/capped.sh`, a cgroup): the kernel would kill the whole export, and a
    resumed one would start the same tests again."""
    group = Path("/proc/self/cgroup")
    path = next((l.split(":", 2)[2] for l in group.read_text().splitlines() if l.startswith("0::")),
                "/") if group.exists() else "/"
    caps = []
    here = Path("/sys/fs/cgroup") / path.lstrip("/")
    for d in (here, *here.parents):
        f = d / "memory.max"
        if f.is_file() and (text := f.read_text().strip()).isdigit():
            caps.append(int(text) / 2**30)
    if caps and jobs * memory_gib > min(caps):
        sys.exit(f"error: --jobs {jobs} x --minimize-memory {memory_gib:g} GiB does not fit in this run's "
                 f"cap of {min(caps):.3g} GiB: lower one of them, or raise MEM")


def translate(c: dict, cmd: list[str], cwd: Path, env: dict[str, str], json_path: Path,
              out_dir: Path, timeout: float, memory_gib: float) -> dict:
    """Run `minimize` (`cmd`, which dumps JSON to stdout) and record the result in `c`:
    `translation` (ok | failed), `json` (relative to `out_dir`), `translation_ms`, and for a
    failure `translation_error` and `translation_cause`."""
    t0 = time.monotonic()
    try:
        p = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True,
                           timeout=timeout, preexec_fn=limit_memory(memory_gib))
    except subprocess.TimeoutExpired:
        c["json"] = None
        c["translation"] = "failed"
        c["translation_error"] = f"minimize timed out after {timeout:.0f} s"
        c["translation_cause"] = "minimize timed out"
        return c
    c["translation_ms"] = round((time.monotonic() - t0) * 1000)
    if p.returncode == 0 and p.stdout.strip():
        json_path.parent.mkdir(parents=True, exist_ok=True)
        json_path.write_text(p.stdout)
        c["json"] = str(json_path.relative_to(out_dir))
        c["translation"] = "ok"
    else:
        c["json"] = None
        c["translation"] = "failed"
        err = p.stderr[-4000:]
        if p.returncode < 0:
            err += f"\nminimize killed by signal {-p.returncode}"
        c["translation_error"] = err
        c["translation_cause"] = (translation_cause(p.stderr) if p.returncode > 0 or p.stderr.strip()
                                  else f"minimize killed by signal {-p.returncode}")
        if "memory allocation of" in p.stderr or "out of memory" in p.stderr.lower():
            c["translation_cause"] = f"minimize out of memory (limit {memory_gib:g} GiB)"
    return c


# ------------------------------------------------------------------- minirun ---

MINIRUN_NONDET = "minirun's runs gave different results (random addresses or scheduling)"


def reference_one(e: dict, out_dir: Path, minirun: Path, env: dict[str, str],
                  timeout: float) -> dict | None:
    """One `minirun` run on the test's JSON, in the manifest's terms."""
    if e.get("translation") != "ok":
        return None
    cmd = [str(minirun), *e["machine_flags"], str(out_dir / e["json"])]
    t0 = time.monotonic()
    try:
        p = subprocess.run(cmd, env=env, capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return {"outcome": "timeout", "time_ms": round((time.monotonic() - t0) * 1000)}
    ms = round((time.monotonic() - t0) * 1000)
    # Any run of minirun without `fatal error:` stopped normally, unless it crashed (a Rust panic
    # in minirun: no `fatal error:` line, nonzero exit).
    r = mr.parse_outcome(p.stderr, "pass")
    if r["outcome"] == "stop" and p.returncode != 0:
        m = re.search(r"panicked at [^\n]*\n([^\n]*)", p.stderr)
        r = {"outcome": "minirun_crash", "message": m[1] if m else p.stderr[-300:]}
    return {**r, "stdout": p.stdout, "stderr": p.stderr, "exit_code": p.returncode,
            "time_ms": ms}


def result_key(r: dict) -> tuple:
    """What two runs are compared on (the runner's `resultMatches`)."""
    return (r.get("outcome"), r.get("ub_message"), r.get("message"), r.get("stdout"))


def reference_runs(e: dict, out_dir: Path, minirun: Path, env: dict[str, str], timeout: float,
                   runs: int, repeat_below_ms: int) -> tuple[dict | None, list[dict]]:
    """`minirun` run up to `runs` times: the first result and the other distinct results.
    `minirun` picks allocation addresses and thread schedules at random (libspecr `pick` uses
    `thread_rng`), so one run is one sample of the program's behaviours. Only tests whose first
    run took less than `repeat_below_ms` are repeated (long runs would dominate the export)."""
    first = reference_one(e, out_dir, minirun, env, timeout)
    if first is None or first["outcome"] == "timeout" or first["time_ms"] >= repeat_below_ms:
        return first, []
    seen, alts = {result_key(first)}, []
    for _ in range(runs - 1):
        r = reference_one(e, out_dir, minirun, env, timeout)
        if r["outcome"] != "timeout" and result_key(r) not in seen:
            seen.add(result_key(r))
            alts.append({k: r[k] for k in ("outcome", "ub_message", "message", "stdout") if k in r})
    return first, alts


def add_references(entries: list[dict], out_dir: Path, minirun: Path, env: dict[str, str],
                   jobs: int, timeout: float, runs: int,
                   compare: Callable[[dict], str | None],
                   classify: Callable[[dict], str] | None = None,
                   repeat_below_ms: int = 1000) -> None:
    """Set `reference`, `reference_runs`, `reference_alternatives` (and `nondeterministic`),
    `minirun_verified`, and for a mismatch with the suite `minirun_mismatch` (`compare`'s
    reason) and `mismatch_class` (`classify`)."""
    with cf.ThreadPoolExecutor(jobs) as ex:
        refs = list(ex.map(lambda e: reference_runs(e, out_dir, minirun, env, timeout, runs,
                                                    repeat_below_ms), entries))
    for e, (ref, alts) in zip(entries, refs):
        for k in ("minirun_mismatch", "mismatch_class", "reference_alternatives"):
            e.pop(k, None)
        if e.get("nondeterministic") == MINIRUN_NONDET:
            e.pop("nondeterministic")
        if e.get("translation") != "ok":
            e.pop("reference", None)
            e.pop("reference_runs", None)
            e.pop("minirun_verified", None)
            continue
        e["reference"] = ref
        e["reference_runs"] = 1 + (runs - 1 if ref["outcome"] != "timeout"
                                   and ref["time_ms"] < repeat_below_ms else 0)
        if alts:
            e["reference_alternatives"] = alts
            e.setdefault("nondeterministic", MINIRUN_NONDET)
        why = compare(e)
        e["minirun_verified"] = why is None
        if why:
            e["minirun_mismatch"] = why
            if classify:
                e["mismatch_class"] = classify(e)


# ---------------------------------------------------------------- checkpoint ---

class Checkpoint:
    """Translation results, one JSON line per case, so that an interrupted export resumes
    (`--resume`). A case is reused when the fields in `keys` are unchanged, its JSON still
    exists, and it was not killed without a diagnostic (those are retried)."""

    def __init__(self, path: Path, out_dir: Path, resume: bool, keys: tuple[str, ...],
                 keep: bool = False):
        """`keep` (a filtered run): neither reuse nor delete the file, only append to it (a
        later line for a case supersedes earlier ones)."""
        self.path, self.keys, self.lock = path, keys, threading.Lock()
        self.done: dict[str, dict] = {}
        if resume and path.exists():
            for line in path.read_text().splitlines():
                e = json.loads(line)
                if e.get("translation") == "failed" and not (e.get("translation_error") or "").strip():
                    continue
                if e.get("translation") != "ok" or (out_dir / e["json"]).exists():
                    if e.get("translation") == "failed" and "translation_cause" not in e:
                        e["translation_cause"] = translation_cause(e.get("translation_error") or "")
                    self.done[e["id"]] = e
        if not resume and not keep:
            path.unlink(missing_ok=True)
        path.parent.mkdir(parents=True, exist_ok=True)

    def get(self, c: dict) -> dict | None:
        if c.get("skipped"):
            return None  # skipped before translation: nothing to reuse
        prev = self.done.get(c["id"])
        if prev is not None and all(prev.get(k) == c.get(k) for k in self.keys):
            return prev
        return None

    def put(self, r: dict) -> None:
        with self.lock, open(self.path, "a") as f:
            f.write(json.dumps(r) + "\n")


def run_parallel(cases: list[dict], jobs: int, one: Callable[[dict], dict],
                 ckpt: Checkpoint, label: str = "") -> list[dict]:
    """`one` on every case not in the checkpoint, `jobs` at a time, with progress on stderr."""
    done = [0]
    lock = threading.Lock()

    def wrapped(c: dict) -> dict:
        r = ckpt.get(c)
        if r is None:
            r = one(c)
            ckpt.put(r)
        with lock:
            done[0] += 1
            if done[0] % 50 == 0:
                print(f"  {label}{done[0]}/{len(cases)}", file=sys.stderr, flush=True)
        return r

    with cf.ThreadPoolExecutor(jobs) as ex:
        return list(ex.map(wrapped, cases))


def summary(entries: list[dict], suite_name: str) -> None:
    from collections import Counter
    c = Counter("skipped" if e.get("skipped") else e.get("translation") for e in entries)
    print(f"cases {len(entries)}: {dict(c)}", file=sys.stderr)
    ok = [e for e in entries if e.get("translation") == "ok"]
    v = sum(1 for e in ok if e.get("minirun_verified"))
    print(f"minirun matches {suite_name}'s expectation on {v}/{len(ok)} translated", file=sys.stderr)
    for k, n in Counter(e["mismatch_class"] for e in ok if e.get("mismatch_class")).most_common():
        print(f"  {n:4} {k}", file=sys.stderr)

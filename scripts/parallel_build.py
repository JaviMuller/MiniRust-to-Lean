#!/usr/bin/env python3
"""Parallel rebuild of the Lean modules, within a memory budget, longest chain first.

Builds every stale module of the workspace with its own capped `lake build <module>`
(`scripts/capped.sh`: memory cap, no swap, time limit), as many at once as the memory budget
allows, then `lake build` (every default target), the warning list and `check_trusted.sh`.

* **Costs** (`docs/perf/build-costs.json`): each module's wall time and peak memory, updated after
  every run. The peak is the build's own cgroup's (`memory.peak`: `lake`, `lean` and the page
  cache charged to them), the quantity its cap limits. A module without a measurement
  gets the default memory estimate and a time estimate of 60 s.
* **Order:** a module is ready when every module it imports is built. Among the ready ones, the
  highest priority first: its own time plus the longest chain of modules that import it (the
  critical path), so the long chain starts first and the rest fills the budget around it.
* **Memory:** a module's cap is `margin × peak + flat` (`--margin` 1.1, `--flat-gb` 1: a 15 GB
  build gets 17.5 GB, a 3 GB build 4.3 GB; the flat part covers small builds' variation); it starts
  only if the caps of the running builds plus its own fit in the budget. If the first-priority
  module does not fit, only short ready modules (at most `BACKFILL_SECS`, 10 min) fill the
  space, so that the waiting one starts soon (backfilling).
* **Budget, per machine:** by default the machine's memory (`MemTotal` in `/proc/meminfo`) minus
  a reserve for the system and other services (`--reserve-gb`, default 4: about 3 GB are in use
  outside the builds; `lake` itself counts inside each build's cap and peak; the 32 GB WSL machine gets
  27 GB), and at most one build per two cores. Raise the reserve, or lower the budget file, while
  something else runs (probes, VerificationGym's servers under load). `--budget-gb` or the environment variable
  `MINIRUST_BUILD_BUDGET_GB` sets it explicitly; `--max-jobs` or `MINIRUST_BUILD_JOBS` the jobs.
  The measured peaks in `build-costs.json` are properties of the modules, not of the machine, so
  the same file serves every machine.
* **Budget at runtime:** the file `build/rebuild/budget-gb`, if written while the run is going (a
  file left by an earlier run is ignored), overrides the budget
  and is read again before each start, e.g. lowered while a probe runs next to the build.
* **Failures:** a build killed by its memory cap is retried with a 1.5× larger cap (alone if
  need be, up to the budget); another failure marks the module failed, its dependents are skipped
  and the rest goes on. The log of each build is `build/rebuild/par-<module>.log`; progress lines
  (`<module> exit <code> <secs> s <peak> MB`) go to `build/rebuild/progress-par.txt`.

Usage:
  python3 -I scripts/parallel_build.py [--budget-gb N | --reserve-gb 6] [--max-jobs N] [--default-gb 6]
      [--margin 1.1] [--flat-gb 1] [--dry-run] [--no-final]
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "src"
COSTS = ROOT / "docs" / "perf" / "build-costs.json"
WORK = ROOT / "build" / "rebuild"
PROGRESS = WORK / "progress-par.txt"
BUDGET_FILE = WORK / "budget-gb"
CAPPED = ROOT / "scripts" / "capped.sh"
BACKFILL_SECS = 600  # the longest module that may start while a higher-priority one waits for memory
SECS_LIMIT = 10800  # per module


def log(msg: str) -> None:
    line = f"{time.strftime('%H:%M:%S')} {msg}"
    print(line, flush=True)


def progress(msg: str) -> None:
    with PROGRESS.open("a") as f:
        f.write(msg + "\n")


def module_path(mod: str) -> Path:
    return SRC / (mod.replace(".", "/") + ".lean")


def all_modules() -> set[str]:
    return {str(p.relative_to(SRC).with_suffix("")).replace("/", ".") for p in SRC.rglob("*.lean")}


def local_imports(mod: str, mods: set[str]) -> list[str]:
    out = []
    p = module_path(mod)
    if not p.exists():
        return out
    for line in p.read_text().splitlines():
        m = re.match(r"\s*import\s+(\S+)", line)
        if m and m.group(1) in mods:
            out.append(m.group(1))
    return out


def load_costs() -> dict:
    if COSTS.exists():
        return json.loads(COSTS.read_text())
    return {}


def save_costs(costs: dict) -> None:
    COSTS.parent.mkdir(parents=True, exist_ok=True)
    COSTS.write_text(json.dumps(dict(sorted(costs.items())), indent=1) + "\n")


def seed_times(costs: dict) -> None:
    """Times from earlier sequential rebuild logs, for modules never measured here."""
    for f in sorted(WORK.glob("progress-main*.txt")):
        for line in f.read_text().splitlines():
            m = re.match(r"(\S+) exit 0 (\d+) s$", line)
            if m and m.group(1) != "all":
                c = costs.setdefault(m.group(1), {})
                if "secs" not in c:
                    c["secs"] = int(m.group(2))
                    c["source"] = f.name


def stale_modules(mods: set[str], deps: dict[str, list[str]]) -> set[str]:
    """Modules Lake would rebuild (`lake build --no-build` lists them), with every module that
    imports one of them."""
    r = subprocess.run(
        ["env", "MEM=8G", "SECS=900", "nice", "-n", "19", str(CAPPED), "lake", "build", "--no-build"],
        cwd=ROOT, capture_output=True, text=True)
    listed = {l[2:].strip() for l in (r.stdout + r.stderr).splitlines() if l.startswith("- ")}
    stale = {m for m in listed if m in mods}
    changed = True
    while changed:
        changed = False
        for m in mods:
            if m not in stale and any(d in stale for d in deps[m]):
                stale.add(m)
                changed = True
    return stale


def machine_memory_gb() -> float:
    """Total memory of this machine (`MemTotal`), in GB; 32 if it cannot be read."""
    try:
        for line in Path("/proc/meminfo").read_text().splitlines():
            if line.startswith("MemTotal:"):
                return int(line.split()[1]) / 1024 / 1024
    except (OSError, ValueError, IndexError):
        pass
    return 32.0


def default_budget_gb(reserve: float) -> float:
    env = os.environ.get("MINIRUST_BUILD_BUDGET_GB")
    if env:
        return float(env)
    return max(machine_memory_gb() - reserve, 2.0)


def default_jobs() -> int:
    env = os.environ.get("MINIRUST_BUILD_JOBS")
    if env:
        return int(env)
    return max((os.cpu_count() or 2) // 2, 1)


RUN_START = time.time()


def budget_gb(default: float) -> float:
    """The live budget: `build/rebuild/budget-gb` if it was written during this run (a file left by
    an earlier run would silently override `--budget-gb`), otherwise `default`."""
    try:
        if BUDGET_FILE.stat().st_mtime < RUN_START:
            return default
        return float(BUDGET_FILE.read_text().strip())
    except (OSError, ValueError):
        return default


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--budget-gb", type=float, default=None,
                    help="memory budget (default: machine memory minus --reserve-gb)")
    ap.add_argument("--reserve-gb", type=float, default=4.0,
                    help="memory left to the system and other services (default 4)")
    ap.add_argument("--max-jobs", type=int, default=None, help="default: one per two cores")
    ap.add_argument("--default-gb", type=float, default=6.0,
                    help="cap of a module without a measured peak (too small: retried 1.5 times larger)")
    ap.add_argument("--margin", type=float, default=1.1, help="cap = margin × peak + flat-gb")
    ap.add_argument("--flat-gb", type=float, default=1.0, help="cap = margin × peak + flat-gb")
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--no-final", action="store_true", help="skip lake build of all, warnings, check_trusted")
    ap.add_argument("--exclude", action="append", default=[], metavar="REGEX",
                    help="leave out the stale modules matching REGEX and every module importing them "
                         "(e.g. modules being rewritten elsewhere); implies --no-final")
    args = ap.parse_args()
    if args.budget_gb is None:
        args.budget_gb = default_budget_gb(args.reserve_gb)
    if args.max_jobs is None:
        args.max_jobs = default_jobs()

    WORK.mkdir(parents=True, exist_ok=True)
    mods = all_modules()
    deps = {m: local_imports(m, mods) for m in mods}
    users: dict[str, list[str]] = {m: [] for m in mods}
    for m, ds in deps.items():
        for d in ds:
            users[d].append(m)
    costs = load_costs()
    seed_times(costs)

    def est_secs(m: str) -> float:
        return float(costs.get(m, {}).get("secs", 60))

    def cap_gb(m: str) -> float:
        peak = costs.get(m, {}).get("peak_mb")
        if peak is None:
            return args.default_gb
        return peak / 1024 * args.margin + args.flat_gb

    stale = stale_modules(mods, deps)
    if args.exclude:
        out = {m for m in stale if any(re.search(x, m) for x in args.exclude)}
        todo = list(out)
        while todo:
            for u in users[todo.pop()]:
                if u in stale and u not in out:
                    out.add(u)
                    todo.append(u)
        stale -= out
        args.no_final = True
        log(f"excluded {len(out)} modules: {' '.join(sorted(out))}")
    # priority: own time + longest chain of stale modules importing it
    prio: dict[str, float] = {}

    def chain(m: str) -> float:
        if m not in prio:
            prio[m] = est_secs(m) + max((chain(u) for u in users[m] if u in stale), default=0.0)
        return prio[m]

    for m in stale:
        chain(m)
    total = sum(est_secs(m) for m in stale)
    crit = max(prio.values(), default=0.0)
    log(f"budget {budget_gb(args.budget_gb):.1f} GB (machine {machine_memory_gb():.1f} GB), "
        f"at most {args.max_jobs} builds at once")
    log(f"{len(stale)} stale modules, estimated {total/3600:.1f} h serial, critical path {crit/3600:.1f} h")
    if args.dry_run:
        for m in sorted(stale, key=lambda m: -prio[m]):
            print(f"  {prio[m]:7.0f} {est_secs(m):6.0f} s {cap_gb(m):5.1f} GB {m}")
        return 0

    PROGRESS.write_text("")
    done: set[str] = set()
    failed: set[str] = set()
    skipped: set[str] = set()
    caps: dict[str, float] = {}  # module -> cap of its next attempt
    running: dict[str, tuple[subprocess.Popen, float, float, Path]] = {}  # m -> (proc, cap, start, timefile)

    def ready(m: str) -> bool:
        return all(d not in stale or d in done for d in deps[m])

    def start(m: str, cap: float) -> None:
        logf = WORK / f"par-{m}.log"
        timef = WORK / f"par-{m}.peak"
        timef.unlink(missing_ok=True)
        timef.with_suffix(".start").unlink(missing_ok=True)
        # the peak of the build's own cgroup (lake, lean and the page cache charged to them): the
        # quantity the cap limits, read inside the scope before it ends
        # its start time goes first: `capped.sh` may have waited for memory
        script = ('date +%s > "$3"; lake build "$1"; rc=$?; cg=$(cut -d: -f3 /proc/self/cgroup); '
                  'cat "/sys/fs/cgroup$cg/memory.peak" > "$2" 2>/dev/null; exit $rc')
        cmd = ["env", f"MEM={int(cap * 1024)}M", f"SECS={SECS_LIMIT}", "nice", "-n", "19", str(CAPPED),
               "bash", "-c", script, "_", m, str(timef),
               str(timef.with_suffix(".start"))]
        proc = subprocess.Popen(cmd, cwd=ROOT, stdout=logf.open("w"), stderr=subprocess.STDOUT)
        running[m] = (proc, cap, time.time(), timef)
        log(f"start {m} (cap {cap:.1f} GB, est {est_secs(m):.0f} s, running {len(running)})")

    while True:
        # collect finished builds
        for m, (proc, cap, t0, timef) in list(running.items()):
            rc = proc.poll()
            if rc is None:
                continue
            del running[m]
            try:
                t0 = max(t0, float(timef.with_suffix(".start").read_text()))
            except (OSError, ValueError):
                pass
            secs = int(time.time() - t0)
            peak_mb = None
            try:
                peak_mb = int(timef.read_text().strip()) // (1024 * 1024)
            except (OSError, ValueError):
                pass
            # the cap kills `lean`, and `lake` then fails with exit 1: recognise the kill in the logs.
            # When the kernel's OOM killer hits the scope, systemd stops the whole scope (SIGTERM to
            # every process, exit -15/143) before the peak is written: a SIGTERM without a peak
            # file is a memory kill too (seen 2026-12-16; a time-limit kill exits 124).
            logtext = (WORK / f"par-{m}.log").read_text(errors="replace")
            killed = rc in (137, -9) or bool(re.search(
                r"signal 9|SIGKILL|Killed|exit code 137|code 137|status 137", logtext)) or (
                rc != 0 and peak_mb is not None and peak_mb >= 0.97 * cap * 1024) or (
                rc in (-15, 143) and peak_mb is None)
            progress(f"{m} exit {rc} {secs} s {peak_mb} MB")
            if rc == 0:
                done.add(m)
                c = costs.setdefault(m, {})
                c["secs"] = secs
                if peak_mb is not None:
                    c["peak_mb"] = peak_mb
                c["source"] = time.strftime("%Y-%m-%d")
                save_costs(costs)
                log(f"done {m} {secs} s {peak_mb} MB")
            elif killed and cap < budget_gb(args.budget_gb):
                caps[m] = min(cap * 1.5, budget_gb(args.budget_gb))
                log(f"memory cap hit: {m} at {cap:.1f} GB, retry with {caps[m]:.1f} GB")
            else:
                failed.add(m)
                log(f"FAILED {m} (exit {rc}); see {WORK / f'par-{m}.log'}")
                todo = [m]
                while todo:
                    for u in users[todo.pop()]:
                        if u in stale and u not in skipped:
                            skipped.add(u)
                            todo.append(u)
        pending = [m for m in stale if m not in done and m not in failed and m not in skipped
                   and m not in running]
        if not pending and not running:
            break
        # start what fits, highest priority first
        budget = budget_gb(args.budget_gb)
        used = sum(c for (_, c, _, _) in running.values())
        blocked = False  # a higher-priority module is waiting for memory
        for m in sorted((m for m in pending if ready(m)), key=lambda m: -prio[m]):
            if len(running) >= args.max_jobs:
                break
            cap = caps.get(m, cap_gb(m))
            if cap > budget:  # never fits: run it alone with the whole budget
                if running:
                    blocked = True
                    continue
                cap = budget
            # once a higher-priority module waits for memory (e.g. a retry with a larger cap),
            # only short modules fill the gap, so that the memory it needs frees up soon
            # (seen 2026-12-16: retries of the critical path starved behind long backfills)
            if used + cap <= budget and (not blocked or est_secs(m) <= BACKFILL_SECS):
                start(m, cap)
                used += cap
            else:
                blocked = True
        time.sleep(5)

    progress(f"modules: {len(done)} built, {len(failed)} failed, {len(skipped)} skipped")
    if failed:
        progress("FAILED " + " ".join(sorted(failed)))
        log("failures: " + ", ".join(sorted(failed)))
        return 1
    if args.no_final:
        return 0
    t0 = time.time()
    # every module is built: this run only checks that and links the executables, so it must not
    # reserve the whole budget in the machine-wide queue of capped.sh
    r = subprocess.run(["env", f"MEM={int(min(10, budget_gb(args.budget_gb)))}G", f"SECS={SECS_LIMIT}", "nice", "-n", "19",
                        str(CAPPED), "lake", "build"], cwd=ROOT, stdout=(WORK / "par-all.log").open("w"),
                       stderr=subprocess.STDOUT)
    progress(f"all exit {r.returncode} {int(time.time() - t0)} s")
    warns = sorted({l for f in WORK.glob("par-*.log") for l in f.read_text(errors="replace").splitlines()
                    if l.startswith("warning")})
    (WORK / "par-warnings.txt").write_text("\n".join(warns) + "\n")
    progress(f"warnings: {len(warns)}")
    r2 = subprocess.run(["env", "MEM=10G", "SECS=3600", "nice", "-n", "19", str(CAPPED),
                         str(ROOT / "scripts" / "check_trusted.sh")], cwd=ROOT,
                        stdout=(WORK / "trusted-par.txt").open("w"), stderr=subprocess.STDOUT)
    progress(f"check_trusted exit {r2.returncode}")
    progress("DONE")
    return 0 if r.returncode == 0 and r2.returncode == 0 else 1


if __name__ == "__main__":
    sys.exit(main())

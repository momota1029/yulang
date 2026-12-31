"""Run from repository root. Link once per release, then compare the two workers."""
import argparse
import json
import os
from pathlib import Path
import runpy
from statistics import median
import subprocess
import sys

driver = runpy.run_path("tools/script-time/compare.py")
cases = ("stationarity", "regression", "overlap", "arithmetic", *driver["COMPILE_CASES"])


def link(release, output, lib):
    dirs = [release / "deps", *release.glob("build/*/*/out")]
    args = ["rustc", "--edition=2024", "-O", Path(__file__).with_name("probe.rs")]
    for d in dirs:
        args += ["-L", f"dependency={d}", "-L", f"native={d}"]
    for name in ("libc", "mimalloc"):
        [artifact] = [p for d in dirs for p in d.glob(f"lib{name}-*.rlib")]
        args += ["--extern", f"{name}={artifact}"]
    args += ["--extern", f"yu_core={lib or release / 'libyu_core.rlib'}"]
    subprocess.run([*args, "-o", output], check=True)


def measure(worker, case, repeat):
    batch = 1 if case < 2 else repeat if case < 4 else 32 * repeat
    print(case, batch, file=worker.stdin, flush=True)
    cpu, wall = map(int, worker.stdout.readline().split())
    return dict(batch=batch, cpu_ns=cpu, wall_ns=wall)


def compare(before, after, cpu, repeat):
    os.environ.update(YUAMI_CACHE="off", YULANG_CACHE="off")
    builds = dict(baseline=before.resolve(), candidate=after.resolve())
    records = driver["collect"](builds, cpu, cases, repeat, measure=measure, pairs=3, peak_rss=True)
    for row in records:
        row["count"] = row.pop("batch")
        print(json.dumps(row))
    summarize(records)


def summarize(records):
    print("Per check/compile, ms median [min..max]  baseline  candidate  change", file=sys.stderr)
    for case in dict.fromkeys(r["case"] for r in records):
        for key in ("cpu_ns", "wall_ns"):
            line, mids = [f"{case:15} {key[:-3]:4}"], []
            for build in ("baseline", "candidate"):
                values = [r[key]/1e6/r["count"] for r in records if r["sample"]
                          and r["case"] == case and r["build"] == build]
                mids.append(median(values))
                line.append(f"{mids[-1]:8.3f} [{min(values):.3f}..{max(values):.3f}]")
            print(*line, f"{mids[1]/mids[0]-1:+.1%}", file=sys.stderr)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("first", type=Path, help="baseline worker, release dir or JSON lines")
    p.add_argument("second", nargs="?", type=Path, help="candidate worker, or output path with --link")
    p.add_argument("--link", action="store_true")
    p.add_argument("--lib", type=Path, help="specific libyu_core.rlib for --link")
    p.add_argument("--cpu", type=int, default=min(os.sched_getaffinity(0)))
    p.add_argument("--repeat-small", type=int, default=1, help="batch multiplier for short cases")
    a = p.parse_args()
    if a.second is None:
        summarize([json.loads(line) for line in a.first.read_text().splitlines()])
    elif a.link:
        link(a.first, a.second, a.lib)
    elif "YUAMI_WIDE_PROBE" in os.environ:
        p.error("use the baseline worker's --pair option for the extended case order")
    else:
        compare(a.first, a.second, a.cpu, a.repeat_small)

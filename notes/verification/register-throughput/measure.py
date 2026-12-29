"""Compare two builds on one logical CPU, alternating the first worker."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "tools/script-time"))
from compare import collect, summarize

CASES = dict(prepend=1, init=1, division=4, float=4, swap=4, fib=4, header=1000, parse=12)
# Iterations per sample for each logical length, including the short-run boundary.
LENGTHS = {"48": 512, "6000": 64, "600000": 8}


def build(release, target, source=HERE / "measure.rs"):
    args = ["rustc", "-O", "--edition=2024", source]
    dirs = [release / "deps", *release.glob("build/*/*/out")]
    for directory in dirs:
        args.extend(["-L", f"dependency={directory}"])
    for name in ("libc", "mimalloc"):
        lib, = [p for d in dirs for p in d.glob(f"lib{name}-*.rlib")]
        args.extend(["--extern", f"{name}={lib}"])
    for name in ("yu_core", "yu_syntax"):
        args.extend(["--extern", f"{name}={release / ('lib' + name + '.rlib')}"])
    subprocess.run([*args, "-o", target], check=True)


def measure(worker, case):
    if case in LENGTHS:
        index = len(CASES) + list(LENGTHS).index(case)
        count = LENGTHS[case]
    else:
        index = list(CASES).index(case)
        count = CASES[case]
    print(index, count, file=worker.stdin, flush=True)
    cpu, elapsed = map(int, worker.stdout.readline().split())
    return dict(ns=cpu, wall_ns=elapsed, iterations=count)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("old", type=Path)
    parser.add_argument("new", type=Path)
    parser.add_argument("cpu", type=int)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--scalar", action="store_true", help="only compare scalar calls")
    group.add_argument("--lengths", action="store_true", help="vary the signed division loop length")
    args = parser.parse_args()
    cases = ["division", "float", "swap", "fib"] if args.scalar else list(CASES)
    if args.lengths:
        cases = list(LENGTHS)

    def run_case(worker, case, _):
        return measure(worker, cases[case])

    os.environ["YULANG_CACHE"] = "off"
    with tempfile.TemporaryDirectory() as directory:
        binaries = {}
        for name, release in [("baseline", args.old), ("candidate", args.new)]:
            binaries[name] = Path(directory) / name
            build(release, binaries[name])
        rows = collect(binaries, args.cpu, cases, 1,
                       args=cases if args.lengths else (),
                       measure=run_case, pairs=5 if args.lengths else None)
    for r in rows:
        r["count"] = r.pop("iterations")
        print(json.dumps(r))
    for key in ("ns", "wall_ns"):
        print(key, file=sys.stderr)
        summarize([dict(r, ns=r[key]) for r in rows], cases)


if __name__ == "__main__":
    main()

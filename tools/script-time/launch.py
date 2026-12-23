"""Compare one checked input per fresh process, with and without a saved Yulang image."""
import argparse
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import time

import languages


def commands(folder, args, src):
    for name, lib in (("baseline", args.baseline), ("candidate", args.candidate),
                      ("jit", args.jit)):
        if lib is None:
            continue
        command = [lib / "yulang", "run", src]
        yield name, command, None
        # A checked image is published only for a linked file.
        if args.case not in (*languages.MATRICES, "average"):
            continue
        home = folder / name
        home.mkdir(mode=0o700)
        yield name + "-cached", command, home
    for name in languages.other_builds(args.case):
        if name in ("Python", "NumPy"):
            command = [sys.executable, "-B", languages.HERE.with_name("python_case.py"),
                       args.case, name]
        else:
            command = ["Rscript", "--vanilla", languages.HERE.with_suffix(".R"),
                       languages.r_case(name, args.case)]
        yield name, command, None


def measure(args, folder):
    inputs = folder / "inputs"
    languages.prepare(inputs)
    src, out, values = languages.inputs(args.case, inputs)
    expected = out.read_bytes()
    order = list(commands(folder, args, src))
    images = {}
    samples = {name: [] for name, _, _ in order}
    for sample in range(args.pairs + 1):
        for name, command, home in (order if sample % 2 == 0 else reversed(order)):
            env = os.environ.copy()
            if home:
                env.pop("YULANG_CACHE", None)
                env["XDG_CACHE_HOME"] = str(home)
            else:
                env["YULANG_CACHE"] = "off"
            start = time.perf_counter_ns()
            actual = subprocess.check_output(command, env=env)
            ns = time.perf_counter_ns() - start
            if name in languages.other_builds(args.case):
                languages.check(args.case, list(map(float, actual.split())), values)
            elif actual != expected:
                raise ValueError(f"{name} output differs")
            if home:
                paths = list((home / "yulang/checked").glob("*.yuc"))
                if len(paths) != 1:
                    raise ValueError(f"{name} did not produce one checked image")
                stat = paths[0].stat()
                stamp = (stat.st_ino, stat.st_mtime_ns, stat.st_size)
                if images.setdefault(name, stamp) != stamp:
                    raise ValueError(f"{name} replaced the image between runs")
            print(json.dumps(dict(sample=sample, case=args.case, build=name, ns=ns,
                                  cpu=args.cpu)), flush=True)
            if sample:
                samples[name].append(ns / 1e6)
    for name, xs in samples.items():
        print(f"{args.case} {name} {statistics.median(xs):.3f} ({min(xs):.3f}–{max(xs):.3f}) ms",
              file=sys.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("candidate", type=Path, nargs="?")
    parser.add_argument("--jit", type=Path)
    parser.add_argument("--cpu", type=int, default=8)
    parser.add_argument("--pairs", type=int, choices=(3, 5), default=3)
    parser.add_argument("--case", choices=languages.CASES, required=True)
    args = parser.parse_args()
    os.environ.update(OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1", OMP_NUM_THREADS="1")
    os.sched_setaffinity(0, {args.cpu})
    with tempfile.TemporaryDirectory() as tmp:
        measure(args, Path(tmp))


if __name__ == "__main__":
    main()

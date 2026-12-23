"""Compare warmed callback code, vector operations and two orientations of a matrix."""
import argparse
import ast
import json
import math
import os
from pathlib import Path
import re
import runpy
import statistics
import subprocess
import sys
import tempfile
import time
from contextlib import ExitStack
from decimal import Decimal

import compare
from python_case import MATRICES, python_case

HERE = Path(__file__).resolve()
INPUTS = HERE.parents[2] / "notes/verification/2026-12-23-bioc-callbacks/inputs.py"
CASES = ("higher", "mapped", "scalar", "average", *MATRICES)


def prepare(folder, block_size=None):
    runpy.run_path(str(INPUTS))["prepare"](folder)
    (folder / "average.yu").write_text(r"""use std::stats::*
my xs = (0..<200000).map: \i -> 0.25*i-1024.0
say: mean xs
""", encoding="utf-8")
    (folder / "average.out").write_text("23975.875\n", encoding="utf-8")
    (folder / "dense.yu").write_text(r"""use std::bioc::singular::*
use std::bioc::delayed::*
my a = delayed 64000 4: \i j -> 1.0 / (1.0*(j+1) + (1.0*(i+1))/64000.0)
say: singular_values(block_size=63,a)
say: singular_values(block_size=127,a.delayed_transpose)
""", encoding="utf-8")
    # Binary64 values of the prescribed sequential calculation at f9a739a794.
    values = [225.98329067974262, 11.445433791195835, 0.2727096359953394,
              0.003305383629023015]
    row = ", ".join(format(Decimal.from_float(x), "f") for x in values)
    (folder / "dense.out").write_text(f"[{row}]\n" * 2, encoding="utf-8")
    if block_size is not None:
        for name in ("wide-and-tall", "dense"):
            path = folder / (name + ".yu")
            text, count = re.subn(r"block_size=\d+", f"block_size={block_size}",
                                  path.read_text(encoding="utf-8"))
            if count != 2:
                raise ValueError(f"{name} no longer specifies two block sizes")
            path.write_text(text, encoding="utf-8")


def check(case, answer, expected):
    if case == "wide":
        expected = [k * math.sqrt(16000) for k in (4, 3, 2, 1)] * 2
    if len(answer) != len(expected):
        raise ValueError(f"{case}: wrong result length")
    tolerance = {"wide": 3e-11, "dense": 1e-10}.get(case, 0)
    for x, y in zip(answer, expected):
        if not math.isclose(x, y, rel_tol=tolerance):
            raise ValueError(f"{case}: expected {y}, got {x}")


def other_builds(case):
    names = []
    if case not in MATRICES:
        names.extend(("Python", "R"))
    if case != "scalar":
        names.extend(("NumPy", "R-vector"))
    return names


def r_case(name, case):
    return case + ("_vec" if name == "R-vector" and case not in MATRICES else "")


def observe(name, case, programs, r, expected):
    if name in programs:
        return compare.observe(programs[name], 0, 1)
    if name in ("R", "R-vector"):
        print(r_case(name, case), file=r.stdin, flush=True)
        ns, *fields = r.stdout.readline().split()
        ns, answer = int(ns), list(map(float, fields))
    else:
        start = time.perf_counter_ns()
        answer = python_case(case, name == "NumPy")
        ns = time.perf_counter_ns() - start
    check(case, answer, expected)
    return ns


def worker(stack, args):
    proc = stack.enter_context(subprocess.Popen(
        args, text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE))
    ready = proc.stdout.readline().strip().split()
    if not ready or ready[0] != "ready":
        raise RuntimeError(f"{args[0]} failed to start")
    if len(ready) > 1:
        print("R", ready[1], file=sys.stderr)
    return proc


def inputs(case, folder):
    source = "wide-and-tall" if case == "wide" else case
    path = folder / (source + ".yu")
    out = folder / (case + ".out")
    expected = []
    for line in out.read_text().splitlines():
        x = ast.literal_eval(line)
        expected.extend(x if isinstance(x, (tuple, list)) else [x])
    if case == "wide":
        check(case, expected, ())
    return path, out, expected


def collect(case, folder, binaries, r, pairs, block_size):
    path, out, expected = inputs(case, folder)
    records = []
    with ExitStack() as stack:
        programs = {k: worker(stack, [v, path, out]) for k, v in binaries.items()}
        order = list(programs) + other_builds(case)
        for sample in range(pairs + 1):
            for name in (order if sample % 2 == 0 else reversed(order)):
                ns = observe(name, case, programs, r, expected)
                if ns <= 0:
                    raise ValueError("invalid timing")
                row = dict(sample=sample, case=case, build=name, ns=ns,
                           cpu=next(iter(os.sched_getaffinity(0))))
                if name in programs and case in MATRICES:
                    row["block_sizes"] = [block_size] * 2 if block_size else [63, 127]
                print(json.dumps(row), flush=True)
                records.append(row)
    if any(p.returncode for p in programs.values()):
        raise RuntimeError("Yulang worker failed")
    for name in order:
        xs = [r["ns"] / 1e6 for r in records if r["build"] == name and r["sample"]]
        print(f"{case} {name} {statistics.median(xs):.3f} ({min(xs):.3f}–{max(xs):.3f}) ms",
              file=sys.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path, help="Yulang release directory")
    parser.add_argument("candidate", type=Path, nargs="?")
    parser.add_argument("--reference", type=Path, help="earlier Yulang release for a direct comparison")
    parser.add_argument("--jit", type=Path, help="candidate built with the jit feature")
    parser.add_argument("--cpu", type=int, default=8)
    parser.add_argument("--pairs", type=int, choices=(3, 5), default=3)
    parser.add_argument("--case", choices=CASES, action="append")
    parser.add_argument("--block-size", type=int, help="use one block size for both matrix orientations")
    args = parser.parse_args()
    if args.block_size is not None and (args.block_size < 1 or not args.case
                                       or not set(args.case).issubset(MATRICES)):
        parser.error("--block-size requires a positive size and only --case wide or --case dense")
    os.environ.update(OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1", OMP_NUM_THREADS="1",
                      YULANG_CACHE="off")
    import numpy as np
    print("Python", sys.version.split()[0], "NumPy", np.__version__, file=sys.stderr)
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp) / "inputs"
        prepare(folder, args.block_size)
        binaries = {}
        for name, lib in (("reference", args.reference), ("baseline", args.baseline),
                          ("candidate", args.candidate), ("jit", args.jit)):
            if lib:
                binaries[name] = Path(tmp) / name
                cfgs = ("verify_native",) if name == "jit" else ()
                compare.compile_worker(lib, binaries[name], "invocations.rs",
                                       externs=("mimalloc",), cfgs=cfgs)
        os.sched_setaffinity(0, {args.cpu})
        start = time.monotonic()
        with ExitStack() as stack:
            r = worker(stack, ["Rscript", "--vanilla", HERE.with_suffix(".R")])
            for case in args.case or CASES:
                collect(case, folder, binaries, r, args.pairs, args.block_size)
        if r.returncode:
            raise RuntimeError("R failed")
        print(f"{time.monotonic() - start:.3f} s wall time", file=sys.stderr)


if __name__ == "__main__":
    main()

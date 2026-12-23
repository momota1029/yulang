"""Compare warmed callback code, vector operations and two orientations of a matrix."""
import argparse
import ast
import json
import math
import os
from pathlib import Path
import runpy
import statistics
import subprocess
import sys
import tempfile
import time
from contextlib import ExitStack
from decimal import Decimal

import compare

HERE = Path(__file__).resolve()
INPUTS = HERE.parents[2] / "notes/verification/2026-12-23-bioc-callbacks/inputs.py"
MATRICES = ("wide", "dense")
CASES = ("higher", "mapped", "scalar", *MATRICES)


def prepare(folder):
    runpy.run_path(str(INPUTS))["prepare"](folder)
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


def python_case(case, vector):
    import numpy as np

    if case in MATRICES:
        if case == "wide":
            x = np.zeros((64000, 4), order="F")
            for j in range(4):
                x[j*16000:(j+1)*16000, j] = j + 1
        else:
            x = 1.0 / (np.arange(1, 5)[:, None] + np.arange(1, 64001) / 64000.0)
            x = x.T
        return (*np.linalg.svd(x, compute_uv=False), *np.linalg.svd(x.T, compute_uv=False))

    if case == "scalar":
        def step(x, y):
            return x + 1.0 if x < y else x - 1.0
        s = 0.0
        for _ in range(500000):
            s = step(s, 100.0)
        return (s,)

    def affine(k):
        if vector:
            return lambda x: np.where(x < 70000, k*x+1, x-k)
        return lambda x: k*x+1 if x < 70000 else x-k

    answer = []
    for f in (affine(2), lambda x: x*x-5, affine(7)):
        if case == "higher":
            answer.append(f(np.arange(200000)).sum() if vector else sum(map(f, range(200000))))
        else:
            y = f(np.arange(1, 200001)) if vector else list(map(f, range(1, 200001)))
            answer.extend((y[0], y[79999], y[199999]))
            del y
    return answer


def check(case, answer, expected):
    if case == "wide":
        expected = [k * math.sqrt(16000) for k in (4, 3, 2, 1)] * 2
    if len(answer) != len(expected):
        raise ValueError(f"{case}: wrong result length")
    tolerance = {"wide": 3e-11, "dense": 1e-10}.get(case, 0)
    for x, y in zip(answer, expected):
        if not math.isclose(x, y, rel_tol=tolerance):
            raise ValueError(f"{case}: expected {y}, got {x}")


def observe(name, case, programs, r, expected):
    if name in programs:
        return compare.observe(programs[name], 0, 1)
    if name in ("R", "R-vector"):
        suffix = "_vec" if name == "R-vector" and case not in MATRICES else ""
        print(case + suffix, file=r.stdin, flush=True)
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


def collect(case, folder, binaries, r, pairs):
    source = "wide-and-tall" if case == "wide" else case
    path = folder / (source + ".yu")
    out = folder / (case + ".out")
    expected = []
    for line in out.read_text().splitlines():
        x = ast.literal_eval(line)
        expected.extend(x if isinstance(x, (tuple, list)) else [x])
    if case == "wide":
        check(case, expected, ())
    records = []
    with ExitStack() as stack:
        programs = {k: worker(stack, [v, path, out]) for k, v in binaries.items()}
        order = list(programs)
        if case not in MATRICES:
            order.extend(("Python", "R"))
        if case != "scalar":
            order.extend(("NumPy", "R-vector"))
        for sample in range(pairs + 1):
            for name in (order if sample % 2 == 0 else reversed(order)):
                ns = observe(name, case, programs, r, expected)
                if ns <= 0:
                    raise ValueError("invalid timing")
                row = dict(sample=sample, case=case, build=name, ns=ns,
                           cpu=next(iter(os.sched_getaffinity(0))))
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
    parser.add_argument("--jit", type=Path, help="candidate built with the jit feature")
    parser.add_argument("--cpu", type=int, default=8)
    parser.add_argument("--pairs", type=int, choices=(3, 5), default=3)
    parser.add_argument("--case", choices=CASES, action="append")
    args = parser.parse_args()
    os.environ.update(OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1", OMP_NUM_THREADS="1",
                      YULANG_CACHE="off")
    import numpy as np
    print("Python", sys.version.split()[0], "NumPy", np.__version__, file=sys.stderr)
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp) / "inputs"
        prepare(folder)
        binaries = {}
        for name, lib in (("baseline", args.baseline), ("candidate", args.candidate),
                          ("jit", args.jit)):
            if lib:
                binaries[name] = Path(tmp) / name
                compare.compile_worker(lib, binaries[name], "invocations.rs", externs=("mimalloc",))
        os.sched_setaffinity(0, {args.cpu})
        start = time.monotonic()
        with ExitStack() as stack:
            r = worker(stack, ["Rscript", "--vanilla", HERE.with_suffix(".R")])
            for case in args.case or CASES:
                collect(case, folder, binaries, r, args.pairs)
        if r.returncode:
            raise RuntimeError("R failed")
        print(f"{time.monotonic() - start:.3f} s wall time", file=sys.stderr)


if __name__ == "__main__":
    main()

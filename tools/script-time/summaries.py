"""Compare checked invocations with one-thread NumPy and optionally base R."""
import argparse
from contextlib import ExitStack
from decimal import Decimal
import json
import math
import os
from pathlib import Path
import statistics
import sys
import tempfile
import time

import compare
from languages import worker

# Yulang results of the ordered binary64 calculation at 0ce3198da6.
# Use the shortest round-trip decimal here, then expand for say.
RESULTS = {
    "average": (23975.875,),
    "reciprocal": (6.391645405214811e-05,),
    "variance": (208333333.328125,),
    "dot": (39819870712890.625,),
    "mixed_dot": (9376.299643932241,),
    "permuted_average": (1023.49963875,),
    "permuted_dot": (52583633295.5625,),
    "permuted_pairs": (117187, 955.75, 252.125),
    "covariance": (58598291.01464844,),
    "weighted": (33975.41005748621,),
    "wvar": (103128486.84747359,),
    "pairs": (160000, 2976.0, 11000.9375),
}


def prepare(folder, case, prepared=False):
    source = "use std::stats::*\n"
    operation = case.removeprefix("permuted_")
    if operation != case:
        source += r"my xs = (0..<200000).map: \i -> 0.25*std::int::mod(7919*i,16381)-1024.0" + "\n"
        if operation != "average":
            source += r"my ws = (0..<200000).map: \i -> 1.0+std::int::mod(1601*i,8191)*0.0625" + "\n"
        if operation == "pairs":
            source += r"""my l = (0..<200000).map: \i -> xs[i]>0.0
my r = (0..<200000).map: \i -> ws[i]<401.0
"""
    elif case in ("reciprocal", "mixed_dot"):
        source += r"my xs = (0..<200000).map: \i -> 1.0/(i+1.0)" + "\n"
    else:
        source += r"my xs = (0..<200000).map: \i -> 0.25*i-1024.0" + "\n"
    if operation == case and case not in ("average", "reciprocal", "variance"):
        source += r"my ws = (0..<200000).map: \i -> if i < 50000: 0.0 else: 1.0+i*0.0625" + "\n"
    if case == "pairs":
        source += r"""my l = (0..<200000).map: \i -> i > 15999
my r = (0..<200000).map: \i -> i < 176000
"""
    result = {
        "average": "mean xs",
        "reciprocal": "mean xs",
        "variance": "pvariance xs",
        "dot": r"(0..<200000).fold 0.0: \a i -> a+xs[i]*ws[i]",
        "covariance": "pcovariance xs ws",
        "weighted": "weighted_mean ws xs",
        "wvar": "weighted_pvariance ws xs",
        "pairs": "complete_pairs l r xs ws",
    }["dot" if case == "mixed_dot" else operation]
    if prepared:
        source += "say 0\n"
    source += "my p = " + result + "\n"
    if prepared:
        source += "say 1\n"
    if operation == "pairs":
        source += f"say (builtin::length p.x, p.x[0], p.y[{RESULTS[case][0] - 1}])"
    else:
        source += "say p"
    src = folder / (case + ".yu")
    src.write_text(source + "\n", encoding="utf-8")
    out = src.with_suffix(".out")
    parts = [str(x) if isinstance(x, int) or x.is_integer()
             else format(Decimal.from_float(x), "f") for x in RESULTS[case]]
    result = parts[0] if len(parts) == 1 else "(" + ", ".join(parts) + ")"
    out.write_text(("0\n1\n" if prepared else "") + result + "\n", encoding="utf-8")
    return src, out


def numpy_inputs(np, case, inplace):
    masks = w = None
    if case.startswith("permuted_"):
        i = np.arange(200000, dtype=np.int64)

        def column(stride, period, scale, bias):
            if inplace:
                v = stride*i
                np.remainder(v, period, out=v)
                a = v.astype(np.float64)
                a *= scale
                a += bias
                return a
            return np.remainder(stride*i, period)*scale + bias

        x = column(7919, 16381, 0.25, -1024.0)
        if case != "permuted_average":
            w = column(1601, 8191, 0.0625, 1.0)
        if case == "permuted_pairs":
            masks = (x > 0.0, w < 401.0)
        return x, w, masks
    if case == "reciprocal":
        x = np.arange(1, 200001, dtype=np.float64)
        return (np.reciprocal(x, out=x) if inplace else 1.0 / x), w, masks
    i = np.arange(200000, dtype=np.float64)
    if case == "pairs":
        masks = (i > 15999, i < 176000)
    if case not in ("average", "variance"):
        w = i * 0.0625
        w += 1.0
        w[:50000] = 0.0
    if case == "mixed_dot":
        i += 1.0
        return (np.reciprocal(i, out=i) if inplace else 1.0 / i), w, masks
    if inplace:
        x = i
        x *= 0.25
        x -= 1024.0
    else:
        x = 0.25 * i - 1024.0
    return x, w, masks


def numpy_result(np, case, inplace, x, w, masks):
    case = case.removeprefix("permuted_")
    if case in ("average", "reciprocal"):
        return (np.mean(x),)
    if case == "variance":
        return (np.var(x),)
    if case in ("dot", "mixed_dot"):
        return (np.dot(x, w),)
    if case == "covariance":
        return (np.cov(x, w, ddof=0)[0, 1],)
    if case == "weighted":
        return (np.average(x, weights=w),)
    if case == "wvar":
        mean = np.average(x, weights=w)
        if inplace:
            x -= mean
            np.square(x, out=x)
            return (np.average(x, weights=w),)
        return (np.average((x - mean)**2, weights=w),)
    if case == "pairs":
        keep = masks[0] & masks[1]
        return x[keep], w[keep]
    raise ValueError(case)


def answer(case, result):
    if case.removeprefix("permuted_") == "pairs":
        a, b = result
        return (len(a), a[0], b[-1])
    return result


def measure(np, case, folder, binaries, args, r):
    src, out = prepare(folder, case, args.prepared)
    with ExitStack() as stack:
        programs = {k: worker(stack, [v, src, out]) for k, v in binaries.items()}
        names = [*programs, "NumPy", "NumPy-inplace"]
        if r:
            names.append("R")
        times = {key: [] for key in names}
        for sample in range(args.pairs + 1):
            for name in names if sample % 2 == 0 else reversed(names):
                if name in programs:
                    ns = compare.observe(programs[name], 0, 1)
                elif name == "R":
                    print(case, file=r.stdin, flush=True)
                    stamp, *values = r.stdout.readline().split()
                    ns = int(stamp)
                    result = tuple(map(float, values))
                else:
                    inplace = name == "NumPy-inplace"
                    if args.prepared:
                        inputs = numpy_inputs(np, case, inplace)
                        start = time.perf_counter_ns()
                        result = numpy_result(np, case, inplace, *inputs)
                    else:
                        start = time.perf_counter_ns()
                        result = answer(case, numpy_result(np, case, inplace,
                                                          *numpy_inputs(np, case, inplace)))
                    ns = time.perf_counter_ns() - start
                    if args.prepared:
                        # Match the Yulang marker placed before inspecting
                        # (and releasing) the two selected columns.
                        result = answer(case, result)
                        del inputs
                if name not in programs:
                    tol = 0 if case in ("average", "pairs") or case.startswith("permuted_") else 2e-14
                    for a, b in zip(result, RESULTS[case], strict=True):
                        if not math.isclose(a, b, rel_tol=tol):
                            raise ValueError(f"{case} expected {b}, got {a}")
                if ns <= 0:
                    raise ValueError("invalid timing")
                print(json.dumps(dict(case=case, build=name, ns=ns, sample=sample,
                                      cpu=args.cpu, prepared=args.prepared)), flush=True)
                if sample:
                    times[name].append(ns / 1e6)
    if any(p.returncode for p in programs.values()):
        raise RuntimeError("Yulang worker failed")
    for name, xs in times.items():
        print(f"{case} {name} {statistics.median(xs):.3f} ({min(xs):.3f}–{max(xs):.3f}) ms",
              file=sys.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path, help="directory containing release rlibs")
    parser.add_argument("candidate", type=Path, nargs="?")
    parser.add_argument("--baseline-jit", type=Path, help="also time the previous JIT build")
    parser.add_argument("--jit", type=Path)
    parser.add_argument("--cpu", type=int, default=8)
    parser.add_argument("--case", choices=RESULTS, action="append")
    parser.add_argument("--pairs", type=int, choices=(3, 5, 15), default=3)
    parser.add_argument("--prepared", action="store_true", help="exclude column generation")
    parser.add_argument("--r", action="store_true", help="also run a warmed Rscript process")
    parser.add_argument("--counts", action="store_true",
                        help="observe candidate and JIT steps separately after timing")
    args = parser.parse_args()
    os.environ.update(OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1", MKL_NUM_THREADS="1",
                      YULANG_CACHE="off")
    import numpy as np
    print("Python", sys.version.split()[0], "NumPy", np.__version__, file=sys.stderr)
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        programs = {}
        for name in ("baseline", "candidate", "baseline_jit", "jit"):
            lib = getattr(args, name)
            if lib:
                programs[name] = folder / name
                flags = ("verify_native",) if name in ("baseline_jit", "jit") else ()
                if args.prepared:
                    flags += ("prepared_columns",)
                if args.counts and name in ("candidate", "jit"):
                    flags += ("column_counts",)
                compare.compile_worker(lib, programs[name], "invocations.rs",
                                       externs=("mimalloc",), cfgs=flags)
        os.sched_setaffinity(0, {args.cpu})
        start = time.monotonic()
        with ExitStack() as stack:
            r = None
            if args.r:
                mode = "prepared" if args.prepared else "full"
                r = worker(stack, ["Rscript", "--vanilla", Path(__file__).with_suffix(".R"), mode])
            for case in args.case or RESULTS:
                measure(np, case, folder, programs, args, r)
        if r and r.returncode:
            raise RuntimeError("R worker failed")
        print(f"{time.monotonic() - start:.3f} s wall time", file=sys.stderr)


if __name__ == "__main__":
    main()

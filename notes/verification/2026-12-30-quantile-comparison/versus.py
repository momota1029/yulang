"""Time materialized type-7 quantiles, checking every vector before keeping its times."""
import argparse
import ast
import csv
import os
from pathlib import Path
import random
import statistics
import subprocess
from time import perf_counter_ns

for name in ("MKL_NUM_THREADS", "OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[name] = "1"
os.environ.update(YULANG_CACHE="off", YUAMI_CACHE="off")

import numpy as np
import scipy
import scipy.stats

N = 65536
WARM, KEEP = 5, 10
CASES = [(shape, count) for shape in ("scattered", "sorted", "ties")
         for count in ((1, 4, 8, 12, 16) if shape == "scattered" else (4, 8))]


def prepare(folder, shape, count, denominator=32):
    mod = 1021 if shape == "ties" else 1048573
    raw = [i//8 if shape == "sorted" else (i*i*313+17*i) % mod for i in range(N)]
    values = [(x-448)*0.25 for x in raw]
    ordered = sorted(values)
    ps = [(i*13+7) % denominator for i in range(count)]
    probs = [u / denominator for u in ps]
    expected = []
    for u in ps:
        # Exactly representable inputs and interpolation weights.
        i, r = divmod((N-1)*u, denominator)
        expected.append((ordered[i]*(denominator-r) + ordered[i+1]*r) / denominator)
    key = f"{shape}-{count}"
    data = np.array(values, dtype=np.float64)
    data.tofile(folder / f"{key}.bin")
    p = np.array(probs, dtype=np.float64)
    expr = "builtin::int_div i 8" if shape == "sorted" else f"std::int::mod(i*i*313+17*i,{mod})"
    source = f"""use std::time::*
use std::stats::*
my xs = (0..<{N}).map: \\i -> (({expr})-448)*0.25
my ps = {probs}
"""
    for i in range(WARM + KEEP):
        source += f"""my start{i} = clock::now()
my p{i} = quantiles ps xs
my end{i} = clock::now()
say p{i}
say: end{i}.epoch_nanos - start{i}.epoch_nanos
"""
    (folder / f"{key}.yu").write_text(source)
    return key, data, p, expected


def arrays(label, x, p, expected):
    fn = np.quantile if label == "NumPy" else scipy.stats.quantile
    times = []
    for _ in range(WARM + KEEP):
        t0 = perf_counter_ns()
        result = fn(x, p, method="linear")
        times.append(perf_counter_ns()-t0)
        if np.atleast_1d(result).tolist() != expected:
            raise ValueError((label, result, expected))
    return times


def external(cmd, expected):
    proc = subprocess.run(cmd, stdout=subprocess.PIPE, check=True, text=True, timeout=120)
    lines = proc.stdout.splitlines()
    if len(lines) != 2*(WARM + KEEP):
        raise ValueError((cmd, lines[:4], len(lines)))
    for answer in lines[::2]:
        if ast.literal_eval(answer) != expected:
            raise ValueError((cmd, answer, expected))
    return [int(t) for t in lines[1::2]]


def measure(folder, bins, passes, inputs, denominator=32):
    folder.mkdir(exist_ok=True)
    print(np.__version__, scipy.__version__)
    out = {}
    names = [*bins, "R", "NumPy", "SciPy"]
    prepared = [prepare(folder, *args, denominator=denominator) for args in inputs]
    rng = random.Random(20261230)
    with (folder / "raw.csv").open("w") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["input", "pass", "implementation", "iteration", "ns"])
        for block in range(passes):
            rng.shuffle(prepared)
            for key, x, p, expected in prepared:
                order = names.copy()
                rng.shuffle(order)
                for label in order:
                    if label in bins:
                        t = external([bins[label], "run", "--depth", "65536",
                                      folder / f"{key}.yu"], expected)
                    elif label == "R":
                        t = external(["Rscript", "--vanilla", Path(__file__).with_name("type7.R"),
                                      folder / f"{key}.bin", str(N), str(WARM + KEEP),
                                      *map(str, p)], expected)
                    else:
                        t = arrays(label, x, p, expected)
                    if min(t) <= 0:
                        raise ValueError(t)
                    w.writerows((key, block, label, i, v) for i, v in enumerate(t))
                    f.flush()
                    out.setdefault((key, label), []).extend(t[WARM:])
    with (folder / "summary.csv").open("w") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["input", "implementation", "n", "min_ns", "q1_ns", "median_ns", "q3_ns", "max_ns"])
        for shape, n in inputs:
            key = f"{shape}-{n}"
            medians = []
            for label in names:
                v = out[key, label]
                q = statistics.quantiles(v, n=4, method="inclusive")
                w.writerow([key, label, len(v), min(v), *q, max(v)])
                medians.append(f"{q[1]/1e6:.4f}")
            print("|", key, "|", " | ".join(medians), "|")


if __name__ == "__main__":
    args = argparse.ArgumentParser()
    args.add_argument("folder", type=Path)
    args.add_argument("versions", nargs="+", help="label=/path/to/yuami")
    args.add_argument("--pilot", action="store_true")
    args.add_argument("--expanded", action="store_true",
                      help="use more distinct probabilities and 65,536 observations")
    a = args.parse_args()
    binaries = dict(pair.split("=", 1) for pair in a.versions)
    if a.expanded:
        tasks = [(shape, k) for shape in ("scattered", "ties") for k in (8, 12, 16, 20, 32, 48, 49)]
        tasks += [("sorted", 16)]
        measure(a.folder, binaries, 1 if a.pilot else 3, tasks[:1] if a.pilot else tasks, 64)
    else:
        measure(a.folder, binaries, 1 if a.pilot else 3, CASES[:1] if a.pilot else CASES)

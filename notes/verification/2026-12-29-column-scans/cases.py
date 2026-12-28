"""Produce deterministic programs for checking ordered real-valued reductions."""
import math
from random import Random


def column(xs):
    def literal(x):
        if isinstance(x, str):
            return x
        return repr(float(x))
    return "[" + ", ".join(map(literal, xs)) + "]"


def emit(name, xs, ys, ws, ops):
    print(name)
    print("use std::stats::*")
    for key, values in (("xs", xs), ("ys", ys), ("ws", ws)):
        if any(key in op.split() for op in ops):
            print(f"my {key} = {column(values)}")
    for op in ops:
        print(f"say: {op}")
    print()


all_ops = ["center xs", "pvariance xs", "variance xs", "psd xs", "sd xs",
           "sem xs", "pcovariance xs ys", "covariance xs ys", "weighted_mean ws xs",
           "weighted_pvariance ws xs", "zscore xs", "pearson xs ys",
           "kurtosis xs", "skewness xs"]
rng = Random(48120930)
largest = float.fromhex("0x1.fffffffffffffp1023")
tiny = math.ulp(0.0)
boundary = 4e307
for i, xs in enumerate([
        [1, 2, 3],
        [-0.0, 0.0, -0.0],
        [0.125] * 6,
        [largest, -largest, largest, -largest],
        [largest, math.nextafter(largest, 0), largest],
        [boundary, -boundary, boundary, 1.0, -3.0],
        [math.nextafter(boundary, math.inf), -boundary, 1.0, -3.0],
        [tiny, tiny * 2, -tiny, -tiny * 2, -0.0],
        [1e16, 1e16 + 2, 1e16 - 2, 1e16 + 6],
        [1e300, 1.0, -1e300, 2.0, 1e-300],
        [1.0, -1e-303, 3.0, 0.0, largest]]):
    for j, op in enumerate(all_ops):
        emit(f"extreme-{i}-{j}", xs, xs[::-1], [1.0] * (len(xs)-1) + [0.0], [op])
for i, n in enumerate((2, 3, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33,
                       63, 64, 65, 127, 128, 129, 255, 256, 257)):
    for tag, exponent in (("small", -280), ("medium", 1), ("large", 230)):
        xs = [math.ldexp(rng.uniform(-128, 128), exponent) for _ in range(n)]
        ys = rng.sample(xs, n)
        ws = [float(j % 7) for j in range(n)]
        emit(f"{tag}-{i}", xs, ys, ws, all_ops)
for i, xs in enumerate(([], [0.0], ["0.0/0.0", 1.0], [1.0, "1.0/0.0", 2.0],
                        [3.0, 2.0, "-1.0/0.0"])):
    for j, op in enumerate(all_ops):
        emit(f"invalid-{i}-{j}", xs, xs[::-1], [1.0] * len(xs), [op])
for i, ws in enumerate(([1, 2], [0, 0, 0], [1, -1, 1], [tiny, largest, 1],
                        [1, "0.0/0.0", 2], [1, 2, "1.0/0.0"])):
    for j, op in enumerate(all_ops[6:10]):
        emit(f"weights-{i}-{j}", [1, 2, 3], ws, ws, [op])

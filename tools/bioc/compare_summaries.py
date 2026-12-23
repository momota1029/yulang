#!/usr/bin/env python3
"""Cross-check weighted row and column operations against independent exact fractions."""

import argparse
import math
import random
import statistics
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from itertools import accumulate, product
from pathlib import Path

from compare import literal, run


def root(x):
    with localcontext() as context:
        context.prec = 80
        return float((Decimal(x.numerator) / Decimal(x.denominator)).sqrt())


def spread(xs, weights, divisor):
    total = sum(weights)
    center = sum(x * w for x, w in zip(xs, weights, strict=True)) / total
    return sum(w * (x - center) ** 2 for x, w in zip(xs, weights, strict=True)) / divisor


def interpolated(xs, ws):
    # Keep all explicit and implicit zeros in the independent reference.
    pairs = sorted(((x, w) for x, w in zip(xs, ws, strict=True) if w), key=lambda p: p[0])
    values, weights = zip(*pairs, strict=True)
    probabilities = [
        (s - w / 2) / sum(weights) for s, w in zip(accumulate(weights), weights, strict=True)
    ]
    for i, p in enumerate(probabilities):
        if p == Q(1, 2):
            return float(values[i])
        if p > Q(1, 2):
            t = (Q(1, 2) - probabilities[i - 1]) / (p - probabilities[i - 1])
            return float(values[i - 1] + t * (values[i] - values[i - 1]))
    raise AssertionError("weight centers did not bracket the median")


def repeated(xs, counts):
    if sum(counts) < 1000:
        return float(statistics.median(x for x, n in zip(xs, counts, strict=True) for _ in range(n)))
    data = sorted(zip(xs, counts, strict=True))

    def element(rank):
        for x, n in data:
            if rank < n:
                return x
            rank -= n
        raise AssertionError("frequency rank out of bounds")

    return float((element((sum(counts) - 1) // 2) + element(sum(counts) // 2)) / 2)


def reference(row, weights, counts):
    xs = list(map(Q, row))
    ws = list(map(Q, weights))
    total = sum(ws)
    var = spread(xs, ws, total - sum(w * w for w in ws) / total)
    pop = spread(xs, ws, total)
    freq = spread(xs, counts, sum(counts) - 1)
    if sum(counts) < 1000:
        expanded = [x for x, n in zip(xs, counts, strict=True) for _ in range(n)]
        assert statistics.variance(expanded) == freq
    med = interpolated(xs, ws)
    fmed = repeated(xs, counts)
    # The public median is rounded to binary64 before centering.
    mad = interpolated([abs(x - Q(med)) for x in xs], ws)
    fmad = repeated([abs(x - Q(fmed)) for x in xs], counts)
    return {
        "weighted_vars": float(var),
        "weighted_sds": root(var),
        "weighted_pvars": float(pop),
        "weighted_psds": root(pop),
        "frequency_vars": float(freq),
        "frequency_sds": root(freq),
        "weighted_medians": med,
        "weighted_mads": mad * 1.4826,
        "frequency_medians": fmed,
        "frequency_mads": fmad * 1.4826,
    }


def cases():
    ties = [list(r) for r in product((-2.0, 0.0, 4.0), repeat=3)]
    yield "ties", ties, [1.0, 2.0, 5.0], [1, 3, 4]
    yield "endpoints", ties, [1.0, 2.0, 1.0], [2, 0, 1]
    rng = random.Random(707)
    rows = [rng.choices([0.0, 0.0, 0.0, -7.25, -1.0, 1.0, 5.5, 6.0], k=17) for _ in range(23)]
    weights = rng.choices([0.0, 0.1, 0.3, 1.0 / 3, 2.0, 5.0, 7.0], k=17)
    yield "gaps", rows, weights, rng.choices(range(8), k=17)
    yield (
        "wide_weights",
        [
            [0.0, 1e150, 0.0, 1e-120],
            [1e140, 1e140, 0.0, 1e-120],
            [1e12, 1e12 + 2**-12, 1e12 - 1, 1e12],
            [0.0, 0.0, 1e-160, -1e-160],
            [1.0, -1.0, 0.0, 0.0],
        ],
        [1e300, 1e-300, 5e-324, 0.0],
        [2**53 + 1, 2**53, 0, 0],
    )
    yield (
        "nearby",
        [
            [float(2**53 + i) for i in (2, 4, 0, 6)],
            [1.0, 1.0 + 2**-52, 1.0, 1.0 - 2**-53],
            [1e-160, 3e-160, 4e-160, -5e-160],
            [0.0, 5e-324, 0.0, 1e-323],
        ],
        [2.0, 2.0, 1.0, 0.0],
        [2, 2, 1, 4],
    )


def verify(args, name, rows, weights, counts):
    expected = [reference(row, weights, counts) for row in rows]
    prog = [
        "use std::bioc::*",
        "use std::bioc::matrix::*",
        "use std::bioc::delayed::*",
        "use std::bioc::sparse::*",
        f"my a = assay_array {literal(rows)}",
        f"my w = {literal(weights)}",
        f"my c = {literal(counts)}",
        "my d = delayed_array a",
        "my m = sparsify_array a",
        "my at = d.delayed_transpose.realize",
        "my dt = d.delayed_transpose",
        "my mt = m.sparse_transpose",
    ]
    checks = []
    for source in ("a", "d", "m", "at", "dt", "mt"):
        axis = "col" if source.endswith("t") else "row"
        for op in expected[0]:
            key = "c" if op.startswith("frequency_") else "w"
            prog.append(f"say: {source}.{axis}_{op} {key}")
            checks.append((source, op))
    results = run(args, f"summaries_{name}", "\n".join(prog) + "\n")
    for (source, op), values in zip(checks, results, strict=True):
        for i, (actual, want) in enumerate(zip(values, expected, strict=True)):
            # Square roots use scaled floating arithmetic. All other
            # references have one final conversion or MAD rescaling.
            value = want[op]
            ulps = 4 if op.endswith("sds") else 1
            if not math.isfinite(actual) or abs(actual - value) > ulps * math.ulp(value):
                raise AssertionError(f"{name}: {source}.{op}[{i}] got {actual}, expected {value}")
    return len(checks) * len(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("--write-yu", type=Path)
    args = parser.parse_args()
    total = 0
    for case in cases():
        total += verify(args, *case)
        print(case[0], "passed")
    print(f"{total} cells matched exact references across both axes of dense, delayed and sparse inputs")


if __name__ == "__main__":
    main()

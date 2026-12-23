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
        "weighted_means": float(sum(x * w for x, w in zip(xs, ws, strict=True)) / total),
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


def masked_cases():
    # Try all admissible masks with hidden stored values, hidden
    # implicit zeros and holes at zero-weight positions.
    values = [0.0, 4.0, 0.0, -2.0, 1.0, 0.0]
    weights = [3.0, 5.0, 7.0, 0.0, 1.0, 2.0]
    counts = [1, 3, 0, 4, 1, 3]
    masks = [
        mask
        for mask in product((True, False), repeat=len(weights))
        if sum(w > 0 for w, ok in zip(weights, mask, strict=True) if ok) >= 2
        and sum(c for c, ok in zip(counts, mask, strict=True) if ok) >= 2
    ]
    yield "boundaries", [values] * len(masks), weights, counts, masks
    yield (
        "unequal_ties",
        [[3.0, -2.0, 0.0, 1.0, -4.0, 0.0, -2.0]] * 2,
        [1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0],
        [1, 2, 3, 4, 5, 6, 7],
        [[True, False, True, True, True, True, True], [True] * 7],
    )
    for name, rows, weights, counts in cases():
        # Deleting the enormous masses must recover tiny ones, even
        # when subtracting two rounded float sums would give zero.
        k = len(weights) // 2
        mask = [False] + [True] * k + [False] + [True] * (len(weights) - k) + [False]
        values = [[0.0] + row[:k] + [11.0] + row[k:] + [0.0] for row in rows]
        w = [1e308] + weights[:k] + [1e308] + weights[k:] + [1e300]
        c = [10**60] + counts[:k] + [0] + counts[k:] + [10**90]
        yield name, values, w, c, [mask] * len(rows)


def verify(args, name, rows, weights, counts, masks=None):
    def observed(values, mask):
        return [v for v, ok in zip(values, mask, strict=True) if ok]

    if masks is None:
        expected = [reference(row, weights, counts) for row in rows]
    else:
        expected = [
            reference(observed(row, bits), observed(weights, bits), observed(counts, bits))
            for row, bits in zip(rows, masks, strict=True)
        ]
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
    prefix = ""
    sources = ("a", "d", "m", "at", "dt", "mt")
    if masks is not None:
        name = f"masked_{name}"
        prefix = "observed_"
        prog += [
            "use std::bioc::missing::*",
            f"my present = {literal(masks)}",
            f"my guard = delayed {len(rows)} {len(weights)}: \\i j ->",
            '    if present[i][j]: a[i][j] else: builtin::abort "masked observation read"',
            "my x = a.with_presence present",
            "my y = guard.with_presence present",
            "my z = m.with_presence present",
            "my xt = x.masked_transpose",
            "my yt = y.masked_transpose",
            "my zt = z.masked_transpose",
        ]
        sources = ("x", "y", "z", "xt", "yt", "zt")
    checks = []
    for source in sources:
        axis = "col" if source.endswith("t") else "row"
        for op in expected[0]:
            key = "c" if op.startswith("frequency_") else "w"
            prog.append(f"say: {source}.{axis}_{prefix}{op} {key}")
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


def long_quantile(n, stored, p):
    """Compute type 7 on a conceptual axis using only exact fractions."""
    negative = sorted(x for x in stored if x < 0)
    positive = sorted(x for x in stored if x > 0)

    def value(k):
        if k < len(negative):
            return Q(negative[k])
        if k >= n - len(positive):
            return Q(positive[k - n])
        return Q(0)

    h = (n - 1) * Q(p)
    k = int(h)
    r = h - k
    return float(value(k) if not r else (1 - r) * value(k) + r * value(k + 1))


def check_long_axes(args):
    sizes = (2**53 + 4, 2**53 + 5, 2**54 + 1, 2**60 + 3, 2**127 + 1, 2**1074 + 1)
    code = ["use std::bioc::sparse::*", "use std::bioc::missing::*"]
    references = []
    stored = [-1e308, -3.0, -2.0, -1e-307, 3.0, 5.0, 7.0]
    for i, n in enumerate(sizes):
        ps = {0.0, 0.5, 1.0}
        for k in range(5):
            edge = float(Q(k, n - 1))
            ps.update([edge, math.nextafter(edge, 1.0), 1.0 - edge, math.nextafter(1.0 - edge, 0.0)])
        ps = sorted(ps)
        ids = literal(list(range(len(stored))))
        cols = literal([0] * len(stored))
        code.append(f"my s{i} = sparse_matrix {n} 1 {ids} {cols} {literal(stored)}")
        code.append(f"say: s{i}.col_quantiles {literal(ps)}")
        code.append(f"say: (s{i}.with_missing [1,9] [0,0]).col_observed_quantiles {literal(ps)}")
        for count, xs in ((n, stored), (n - 2, stored[:1] + stored[2:])):
            references.append([long_quantile(count, xs, p) for p in ps])
    results = run(args, "summaries_long_quantiles", "\n".join(code) + "\n")
    for i, (result, expected) in enumerate(zip(results, references, strict=True)):
        if result != [expected]:
            raise AssertionError(f"long quantiles case {i}: {result} vs {[expected]}")
    return sum(map(len, references))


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
    masked = sum(verify(args, *case) for case in masked_cases())
    print(f"{masked} masked cells matched separately filtered values and weights")
    print(f"{check_long_axes(args)} long-axis quantiles matched exact fractions")


if __name__ == "__main__":
    main()

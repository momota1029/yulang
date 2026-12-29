#!/usr/bin/env python3
"""Compare neighborhood bounds to exhaustive tied selections on small tables."""

import argparse
from itertools import combinations, product
from pathlib import Path
from random import Random

from compare import close, literal, run


def program(x, y, ids, levels, tolerance):
    return f"""use std::bioc::manifold::*
use std::stats::distance::*
my a = precomputed {literal(x)}
my b = precomputed {literal(y)}
my ks = {literal(levels)}
my ids = {literal(ids)}
my tolerance = {tolerance}
my both = a.retention_bounds_distances_at ks tolerance ids b
for r in both:
    say [r.k,r.subjects]
    say r.ids
    say r.shared
    say r.min_shared
    say r.expected_shared
    say r.max_shared
    say [r.retention,r.lower,r.expected_retention,r.upper]
my boundary (s:neighbor_boundary) =
    say s.cutoff
    say s.closer
    say s.tied
    say s.slots
for i in ids:
    my detail = a.neighborhood_bounds_distances ks[0] tolerance i b
    boundary detail.original
    boundary detail.display
    say [detail.shared,detail.min_shared,detail.max_shared]
    say detail.expected_shared
"""


def choices(row, i, k, relative):
    order = sorted((j for j in range(len(row)) if j != i), key=lambda j: (row[j], j))
    d = row[order[k-1]]
    tied = [j for j in order if min(row[j], d) >= (1-relative)*max(row[j], d)]
    closer = [j for j in order if row[j] < d and j not in tied]
    slots = k - len(closer)
    selections = [set(closer).union(option) for option in combinations(tied, slots)]
    return [d, closer, tied, slots], selections, set(order[:k])


def verify(args, name, x, y, relative):
    n = len(x)
    ids = list(reversed(range(n))) + [1]
    levels = [n//2, 1, n-1, *range(2, n-1)]
    outputs = run(args, name, program(x, y, ids, levels, relative))
    expected, details = [], []
    total = 0
    for t, k in enumerate(levels):
        matches = []
        for i in ids:
            a, left, first = choices(x[i], i, k, relative)
            b, right, second = choices(y[i], i, k, relative)
            overlap = [len(l & r) for l, r in product(left, right)]
            total += len(overlap)
            seen = len(first & second)
            low, high, average = min(overlap), max(overlap), sum(overlap)/len(overlap)
            matches.append((seen, low, average, high))
            if t == 0:
                details.extend([*a, *b, [seen, low, high], average])
        columns = [list(column) for column in zip(*matches)]
        rates = [sum(column)/(k*len(ids)) for column in columns]
        expected.extend([[k, n], ids, *columns, rates])
    close(name, outputs, expected + details)
    return len(ids)*len(levels), total


def table(n, pool, rng):
    entries = [[0.] * n for _ in range(n)]
    for i in range(n):
        for j in range(i):
            entries[i][j] = entries[j][i] = rng.choice(pool)
    return entries


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("--write-yu", type=Path)
    args = parser.parse_args()
    rng = Random(52)
    x = table(9, [0., 1., 2., 4.], rng)
    y = table(9, [0., 0., 1., 2., 3.], rng)
    z = table(9, [0.], rng)
    huge = table(8, [0., 1.e-300, 2.e-300, 1.e307, 9.e307, 1.7e308], rng)
    fine = table(8, [1., 1.0000000000000002, 1.01, 1.12, 1.23, 1.45], rng)
    cases = [
        ("duplicates", x, y, 0.), ("all_zero", z, z, 0.),
        ("asymmetric", y, x, 0.5), ("all_choices", y, x, 1.),
        ("near", huge, fine, 1.e-12), ("separate_scales", fine, huge, 0.1),
    ]
    rows = pairs = 0
    for label, a, b, tolerance in cases:
        count, choices_checked = verify(args, "boundary_" + label, a, b, tolerance)
        rows += count
        pairs += choices_checked
    print(f"{rows} row and k requests matched exhaustive enumeration of {pairs} pairs of neighbor sets")


if __name__ == "__main__":
    main()

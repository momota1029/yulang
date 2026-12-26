#!/usr/bin/env python3
"""Check every symmetric dissimilarity on four points with entries 0, 1 or 2."""

import argparse
from itertools import combinations, product
from pathlib import Path

from compare import run
from compare_medoids import brute

PROGRAM = r"""use std::stats::medoids::*
use std::stats::distance::*
my report (fit:medoid_fit) =
    say fit.medoids
    say fit.labels
    say fit.sizes
    say fit.distances
    say fit.history
my digit(i:int, power:int) = 1.0*builtin::int_mod(builtin::int_div(i,power),3)
for i in 0..<729:
    my a = digit i 243
    my b = digit i 81
    my c = digit i 27
    my d = digit i 9
    my e = digit i 3
    my f = digit i 1
    my s = precomputed [[0.0,a,b,c],[a,0.0,d,e],[b,d,0.0,f],[c,e,f,0.0]]
    for k in 1..4:
        report: pam_distances k s
    report: pam_distances_from [2,0] s
"""


def reference(table, k, first):
    centers, history = brute(table, k, first)
    owners = [min(centers, key=lambda j: (row[j], j != i, j)) for i, row in enumerate(table)]
    medoids = list(dict.fromkeys(owners))
    labels = [medoids.index(i) for i in owners]
    sizes = [owners.count(i) for i in medoids]
    distances = [row[j] for row, j in zip(table, owners)]
    return [medoids, labels, sizes, distances, history]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("--write-yu", type=Path)
    args = parser.parse_args()
    actual = run(args, "medoids_exhaustive", PROGRAM)
    edges = list(combinations(range(4), 2))
    count = swaps = 0
    for entries in product(range(3), repeat=len(edges)):
        table = [[0] * 4 for _ in range(4)]
        for (i, j), d in zip(edges, entries):
            table[i][j] = table[j][i] = d
        for k, first in [(1, None), (2, None), (3, None), (4, None), (2, [2, 0])]:
            expected = reference(table, k, first)
            # All costs are multiples of 1/4 and exactly representable.
            got = actual[5 * count:5 * (count + 1)]
            if expected != got:
                raise AssertionError(f"{entries} {k=} {first=}: {got} vs {expected}")
            count += 1
            swaps += len(expected[-1]) - 1
    assert len(actual) == 5 * count
    print(f"{count} fits, {swaps} swaps on {3 ** len(edges)} dissimilarity tables")


if __name__ == "__main__":
    main()

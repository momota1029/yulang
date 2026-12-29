#!/usr/bin/env python3
"""Recompute DIANA by exact fractions and recursive splits on all four-point tables."""

import argparse
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path

from compare import literal, run

PAIRS = list(combinations(range(4), 2))


def split(rows, table):
    if len(rows) == 1:
        return rows, []
    height = max(table[i][j] for i, j in combinations(rows, 2))

    def average(i, group):
        others = [j for j in group if i != j]
        return Fraction(sum(table[i][j] for j in others), len(others))

    new = [max(rows, key=lambda i: average(i, rows))]
    old = [i for i in rows if i not in new]
    while len(old) > 1:
        gain = {i: average(i, old) - average(i, new) for i in old}
        winner = max(old, key=gain.get)
        if gain[winner] <= 0:
            break
        new.append(winner)
        old.remove(winner)
    first, second = sorted((old, sorted(new)))
    left, a = split(first, table)
    right, b = split(second, table)
    return left + right, a + [height] + b


def tree(entries):
    table = [[0] * 4 for _ in range(4)]
    for (i, j), d in zip(PAIRS, entries, strict=True):
        table[i][j] = table[j][i] = d
    leaves, gaps = split(list(range(4)), table)
    # Descend from the root. Split the largest gap, preferring the left
    # boundary on ties. This avoids using the CLI's bottom-up joins.
    ids = [0] * 4
    depths = [0] * 4
    heights = [0] * 4
    cuts = [ids.copy()]
    sizes = []
    for code, boundary in enumerate(sorted(range(3), key=lambda j: -gaps[j]), 1):
        label = ids[leaves[boundary]]
        sizes.append(ids.count(label))
        for j, i in enumerate(leaves):
            if ids[i] != label:
                continue
            depths[i] += 1
            heights[i] = gaps[boundary]
            if j > boundary:
                ids[i] = code
        order = list(dict.fromkeys(ids))
        cuts.append([order.index(i) for i in ids])
    return [leaves, sorted(gaps), sizes[::-1], depths, heights, cuts, cuts[1], cuts[2]]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("--write-yu", type=Path)
    args = parser.parse_args()
    cases = list(product(range(3), repeat=len(PAIRS)))
    source = f"""use std::stats::cluster::*
use std::stats::distance::*
my cases:list (list float) = {literal(cases)}
for d in cases:
    my s = precomputed [[0.0,d[0],d[1],d[2]],[d[0],0.0,d[3],d[4]],
                         [d[1],d[3],0.0,d[5]],[d[2],d[4],d[5],0.0]]
    my t = diana_distances s
    say t.leaf_order
    say t.heights
    say t.merged_sizes
    say t.leaf_depths
    say t.leaf_heights
    say: (1..4).map: \\k -> t.cut k
    say: diana_distance_groups 2 s
    say: diana_distance_groups 3 s
"""
    result = run(args, "hierarchy_exhaustive", source)
    assert len(result) == 8 * len(cases)
    for i, case in enumerate(cases):
        got = result[8*i:8*(i+1)]
        expected = tree(case)
        if got != expected:
            raise AssertionError(f"{case}: {got} vs {expected}")
    print(f"{len(cases)} trees, {4*len(cases)} cuts and {2*len(cases)} early stops checked")


if __name__ == "__main__":
    main()

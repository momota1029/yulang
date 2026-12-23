#!/usr/bin/env python3
"""Use small point sets for exact interval checks at unbounded integer offsets."""

import argparse
import itertools
import random
from pathlib import Path

from compare import literal, run

HEADER = r"""use std::bioc::ranges::*
use std::bioc::vectors::*
my coords(x: integer_ranges) = [x.starts,x.widths]
my check a b lo width weights =
    my h = find_overlaps a b
    my r = weighted_coverage lo width weights a
    say [h.queries,h.subjects,h.query_counts,h.subject_counts]
    say: a.count_overlaps b
    say: coords a.reduce_ranges
    say: coords a.disjoin_ranges
    say: coords (a.range_union b)
    say: coords (a.intersect_ranges b)
    say: coords (a.setdiff_ranges b)
    say [r.values,r.lengths,r.ends,r.decode_runs]
    say r.sum_runs
"""


def coords(pairs):
    return [[entry[i] for entry in pairs] for i in (0, 1)]


def blocks(points):
    starts = sorted(x for x in points if x - 1 not in points)
    stops = sorted(x for x in points if x + 1 not in points)
    return list(zip(starts, stops, strict=True))


def cover(points):
    return coords([(x, y - x + 1) for x, y in blocks(points)])


def expected(a, b, lo, width, weights):
    hits = [(i, j) for i, (x, u) in enumerate(a) for j, (y, v) in enumerate(b)
            if x < y + v and y < x + u]
    q, s = coords(hits)
    counts = [q.count(i) for i in range(len(a))]
    yield [q, s, counts, [s.count(j) for j in range(len(b))]]
    yield counts

    # A doubled closed grid keeps isolated empty ranges and the gaps
    # between them, even when their boundaries are one integer apart.
    grid = {k for x, u in a for k in range(2 * x, 2 * (x + u) + 1)}
    yield coords([(x // 2, (y - x) // 2) for x, y in blocks(grid)])
    pa, pb = ({k for x, u in t for k in range(x, x + u)} for t in (a, b))
    cuts = sorted({k for x, u in a for k in (x, x + u)})
    yield coords([(x, y - x) for x, y in itertools.pairwise(cuts) if x in pa])
    yield cover(pa | pb)
    yield cover(pa & pb)
    yield cover(pa - pb)

    values = [sum(w for (x, u), w in zip(a, weights, strict=True) if x <= k < x + u)
              for k in range(lo, lo + width)]
    keys, sizes = coords([(k, len(list(g))) for k, g in itertools.groupby(values)])
    yield [keys, sizes, list(itertools.accumulate(sizes)), values]
    yield sum(values)


def interval(spans):
    starts, widths = coords(spans)
    return f"(iranges {literal(starts)} {literal(widths)})"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("--write-yu", type=Path)
    args = parser.parse_args()
    rng = random.Random(5227)
    total = 0
    for batch, offset in enumerate((0, -(2**53 + 1), 2**53 + 1, 10**32, -(10**32))):
        def ranges(size, offset=offset):
            return [(offset + rng.randrange(-9, 9), rng.choice((0, 0, 1, 2, 4, 7)))
                    for _ in range(size)]

        code, want = [HEADER], []
        for n in range(24):
            a, b = ranges(n), ranges((n * 7) % 13)
            weights = [rng.choice((-3, -1, 0, 1, 2, 2**53 + 9)) for _ in a]
            lo = offset + rng.randrange(-15, 12)
            width = (n * 11 + batch) % 32
            code.append(f"check {interval(a)} {interval(b)} ({lo}) {width} {literal(weights)}")
            want.extend(expected(a, b, lo, width, weights))
            total += 1
        name = f"interval_grid_{batch}"
        results = run(args, name, "\n".join(code) + "\n")
        for i, (got, target) in enumerate(zip(results, want, strict=True)):
            if got != target:
                raise AssertionError(f"{name} line {i}: {got} vs {target}")
    print(f"{total} interval pairs matched exact point sets, hits and weighted runs")


if __name__ == "__main__":
    main()

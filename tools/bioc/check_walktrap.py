#!/usr/bin/env python3
"""Check random walks, Ward costs and cuts by enumerating adjacent groups."""

import argparse
from fractions import Fraction
from itertools import combinations
from math import isclose
from pathlib import Path

from compare import close, run
from compare_clusters import measurements

USE = """use std::bioc::walktrap::*
use std::bioc::sparse::*
use std::bioc::graphs::*
my inspect steps g =
    my f = g.walktrap_steps steps
    my t = f.tree
    my ids = (0..<t.size).map: \\i -> i
    say (g.walk_probabilities steps ids).realize
    say f.membership
    say f.scores
    say t.left
    say t.right
    say t.costs
    for step in 0..<builtin::length f.scores:
        say: t.walktrap_cut (t.size-step)
"""


def labels(xs):
    encoding = {}
    return [encoding.setdefault(x, len(encoding)) for x in xs]


def dense(a, steps):
    """Multiply full matrices, using rational entries for the small graphs."""
    n = len(a)
    trans, strengths = [], []
    for i, row in enumerate(a):
        ends = sum(bool(x) for x in row) + bool(row[i])
        added = sum(row) / ends if ends else Fraction(1)
        p = list(row)
        p[i] += added
        strengths.append(sum(p))
        trans.append([x / strengths[-1] for x in p])
    reachable = [s for s, row in zip(strengths, a, strict=True) if any(row)]
    low = min(reachable, default=1)
    ids = range(n)
    prob = [[int(i == j) for j in ids] for i in ids]
    for _ in range(steps):
        prob = [[sum(row[k] * trans[k][j] for k in ids) for j in ids] for row in prob]
    return prob, [low / s for s in strengths]


def candidates(a, prob, metric, groups):
    centers = {}
    for key, rows in groups.items():
        centers[key] = [sum(col) / len(rows) for col in zip(*(prob[i] for i in rows), strict=True)]
    for i, j in combinations(groups, 2):
        x, y = groups[i], groups[j]
        if not any(a[u][v] for u in x for v in y):
            continue
        gap = sum(w * (p - q)**2 for w, p, q in zip(metric, centers[i], centers[j], strict=True))
        yield frozenset([i, j]), gap * len(x) * len(y) / (len(x) + len(y))


def modularity(a, groups):
    total = sum(map(sum, a))
    if not total:
        return 0.0
    inside = sum(a[i][j] for g in groups for i in g for j in g)
    degrees = [sum(sum(a[i]) for i in g) for g in groups]
    return float(inside / total - sum((d / total)**2 for d in degrees))


def verify(tag, a, steps, output):
    n = len(a)
    prob, metric = dense(a, steps)
    actual, best, scores, left, right, costs, *cuts = output
    close(tag + " probabilities", actual, [list(map(float, row)) for row in prob])
    groups = {i: [i] for i in range(n)}
    if len(scores) != len(cuts) or len(cuts) != len(left) + 1:
        raise AssertionError(tag + " invalid history length")
    for step, cut in enumerate(cuts):
        codes = [None] * n
        for key, group in groups.items():
            for i in group:
                codes[i] = key
        close(tag + " replay", cut, labels(codes))
        close(tag + " modularity", scores[step], modularity(a, groups.values()))
        pairs = dict(candidates(a, prob, metric, groups))
        if step == len(left):
            assert not pairs, (tag, "missed adjacent groups")
            break
        i, j = left[step], right[step]
        cost = pairs[frozenset([i, j])]
        close(tag + " cost", costs[step], float(cost))
        low = min(pairs.values())
        if not isclose(cost, low, rel_tol=1e-10, abs_tol=1e-18):
            raise AssertionError(f"{tag} merge {step}: cost {cost} vs minimum {low}")
        groups[n + step] = groups.pop(i) + groups.pop(j)
    close(tag + " selected", best, cuts[scores.index(max(scores))])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("--write-yu", type=Path)
    args = parser.parse_args()
    graphs = []
    for mask in range(64):
        a = [[Fraction(0)] * 4 for _ in range(4)]
        for bit, (i, j) in enumerate(combinations(range(4), 2)):
            a[i][j] = a[j][i] = Fraction((mask >> bit) & 1)
        graphs.append(a)
    graphs.append([[Fraction(x) for x in row] for row in [
        [4, 2, 0, 1], [2, 0, 1, 0], [0, 1, 18, 3], [1, 0, 3, 0],
    ]])
    steps = (1, 2, 4)
    total = 0
    for i in range(0, len(graphs), 8):
        batch = graphs[i:i + 8]
        src = USE
        for a in batch:
            src += f"for k in [1,2,4]: inspect k (sparsify {measurements(a)})\n"
        output = run(args, f"walktrap_small_{i:02d}", src)
        for j, a in enumerate(batch, i):
            for k in steps:
                size = 6 + len(output[2])
                verify(f"graph {j} steps {k}", a, k, output[:size])
                total += size - 7
                output = output[size:]
        assert not output
    print(len(graphs), "graphs,", len(graphs) * len(steps), "walks,", total,
          "merges checked with rational probabilities and all adjacent pairs")


if __name__ == "__main__":
    main()

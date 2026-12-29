#!/usr/bin/env python3
"""Check every simple undirected graph and every partition of four vertices."""

import argparse
from itertools import combinations
from pathlib import Path

from compare import close, literal, run

N = 4
EDGES = list(combinations(range(N), 2))
RESOLUTIONS = [0.0, 1.0, 2.5]


def partitions(prefix):
    if len(prefix) == N:
        yield prefix
    else:
        for i in range(max(prefix) + 2):
            yield from partitions(prefix + [i])


def contract(edges, labels):
    k = max(labels) + 1
    table = [[0] * k for _ in range(k)]
    for i, j in edges:
        table[labels[i]][labels[j]] += 1
        table[labels[j]][labels[i]] += 1
    return table


def score(edges, labels, r):
    table = contract(edges, labels)
    mass = 2 * len(edges)
    if not mass:
        return 0.0
    return sum(row[i] / mass - r * (sum(row) / mass) ** 2 for i, row in enumerate(table))


def components(edges):
    labels = list(range(N))
    for i, j in edges:
        a, b = labels[i], labels[j]
        labels = [a if c == b else c for c in labels]
    order = list(dict.fromkeys(labels))
    return [order.index(c) for c in labels]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("--write-yu", type=Path)
    args = parser.parse_args()
    graphs = [[e for i, e in enumerate(EDGES) if mask & (1 << i)] for mask in range(1 << len(EDGES))]
    inputs = [contract(edges, list(range(N))) for edges in graphs]
    groups = list(partitions([0]))
    source = f"""use std::bioc::communities::*
use std::bioc::sparse::*
my rs = {literal(RESOLUTIONS)}
my groups = {literal(groups)}
my graphs:list (list (list float)) = {literal(inputs)}
for x in graphs:
    my g = sparsify x
    say g.weak_components.membership
    for fit in g.louvain_sweep rs:
        say fit.levels
        say fit.scores
    for a in groups:
        my k = builtin::length (cluster_groups a).levels
        say: (g.cluster_graph a).realize
        say: rs.map: \\r -> g.modularity_at r a
        if k > 1:
            for r in rs:
                my merged = g.merge_communities_at r (k-1) a
                say merged.membership
                say merged.score
"""
    outputs = iter(run(args, "communities_four", source))
    merges = 0
    for edges in graphs:
        close(str(edges), next(outputs), components(edges))
        for r in RESOLUTIONS:
            levels, scores = next(outputs), next(outputs)
            close("initial", levels[0], list(range(N)))
            close(f"{edges} hierarchy at {r}", scores, [score(edges, a, r) for a in levels])
            for a, b, q, t in zip(levels, levels[1:], scores, scores[1:]):
                assert b in groups and max(b) < max(a) and t > q
                assert all(a[i] != a[j] or b[i] == b[j] for i, j in EDGES)
        for a in groups:
            tag = f"{edges} with {a}"
            close(tag, next(outputs), contract(edges, a))
            close(tag, next(outputs), [score(edges, a, r) for r in RESOLUTIONS])
            if max(a) == 0:
                continue
            candidates = [b for b in groups if max(b) == max(a) - 1
                          and all(a[i] != a[j] or b[i] == b[j] for i, j in EDGES)]
            for r in RESOLUTIONS:
                result, value = next(outputs), next(outputs)
                assert result in candidates, (tag, r, result)
                close(tag, value, score(edges, result, r))
                close(tag, value, max(score(edges, b, r) for b in candidates))
                merges += 1
    assert next(outputs, None) is None
    print(f"{len(graphs)} graphs, {len(groups)} partitions, {len(RESOLUTIONS)} resolutions, {merges} best merges")


if __name__ == "__main__":
    main()

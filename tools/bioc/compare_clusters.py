#!/usr/bin/env python3
"""Compare synthetic cluster diagnostics, links and graph scores with R."""

import argparse
import json
import math
from itertools import combinations
from pathlib import Path
import subprocess

from compare import HERE, close, literal, run

PRELUDE = """use std::bioc::bluster::*
use std::bioc::communities::*
use std::bioc::neighbors::*
use std::bioc::sparse::*
use std::stats::partitions::*
my unpack(z: opt float) = case z:
    nil -> []
    just x -> [x]
my values zs = zs.map unpack
"""


def measurements(x):
    return literal([list(map(float, row)) for row in x])


def defined(xs):
    return [[] if x is None else [x] for x in xs]


def diagnostics(args, i, c):
    tag = f"cluster_diagnostics_{i:02}"
    index = "kd_index" if i % 2 else "build_index"
    source = PRELUDE + f"""my x = {measurements(c["x"])}
my a = {literal(c["a"])}
my b = {literal(c["b"])}
my w = {literal(list(map(float, c["weights"])))}
my k = {c["k"][0]}
my idx = x.{index}
my summary = (sparsify x).cluster_summary a
say summary.centers
say: values summary.rmsd
say: x.cluster_sums_of_squares a
my s = idx.approx_silhouette a
say s.width
say s.other
my balanced = idx.neighbor_purity k a
say balanced.radius
my unit = idx.unweighted_purity k a
my weighted = idx.neighbor_purity_with w k a
for p in [balanced,unit,weighted]:
    say p.purity
    say p.maximum
my radius = {float(c["balls"]["replay"][0])}
my equal = a.map: \\_ -> 1.0
for p in [idx.radius_purity radius a, idx.radius_purity_with equal radius a,
          idx.radius_purity_with w radius a]:
    say p.purity
    say p.maximum
say: (a.link_clusters b).weights.realize
say: (a.link_clusters_by link_smaller b).weights.realize
say: (a.link_clusters_by link_larger b).weights.realize
my nested = a.nested_clusters b
say nested.proportions.realize
say nested.closest
say nested.fraction
say nested.ref_score
for r in [a.pairwise_rand b,a.unadjusted_pairwise_rand b]:
    say r.correct
    say r.total
    say: r.ratio.map values
    say r.index
my partitions = [a,b,{literal(c['a'][::-1])}]
say partitions.compare_clusterings
say: partitions.compare_clusterings_by rand_score
my table = sparsify x
say: (table.sparse_sum_features a).matrix.realize
say: (table.sparse_mean_features a).matrix.realize
say: (table.sparse_transpose.sparse_sum_samples a).matrix.sparse_transpose.realize
say: (table.sparse_transpose.sparse_mean_samples a).matrix.sparse_transpose.realize
my q = s.cluster_quality balanced
say q.width
say q.purity
say q.negative
say q.different
"""
    expected = [c["centers"], defined(c["rmsd"]), c["sums"], c["width"], c["other"],
                c["balls"]["radius"][0]]
    for p in c["balls"]["closed"] + c["purities"]:
        expected.extend([p["purity"], p["maximum"]])
    expected.extend(c["links"])
    expected.extend([c["nesting"], c["closest"], c["fraction"], c["ref_score"]])
    for pairs in c["rand"]:
        expected.extend([pairs["correct"], pairs["total"],
                         list(map(defined, pairs["ratio"])), pairs["index"][0]])
    expected.extend(c["comparisons"])
    expected.extend([c["grouped"], c["centers"]] * 2)
    expected.extend(c["quality"])
    close(tag, run(args, tag, source), expected)
    return len(expected)


def modularity(x, labels, resolution):
    degree = [math.fsum(row) for row in x]
    total = math.fsum(degree)
    return math.fsum(
        w / total - resolution * (degree[i] / total) * (degree[j] / total)
        for i, row in enumerate(x)
        for j, w in enumerate(row)
        if labels[i] == labels[j]
    )


def check_merge(tag, c, labels, score):
    start = c["start"]
    groups = dict(zip(start, labels, strict=True))
    if len(set(labels)) != c["target"][0] or [groups[i] for i in start] != labels:
        raise AssertionError(f"{tag} split a group or missed the target")
    # On small graphs exhaust every possible pair, including nonedges.
    best = max(modularity(c["x"], [u if i == v else i for i in start], 1)
               for u, v in combinations(groups, 2))
    close(tag + " best merge", score, best)
    close(tag + " merged score", score, modularity(c["x"], labels, 1))
    if c["merged"] is not None:
        close(tag + " R merge", labels, c["merged"])


def graph(args, i, c):
    tag = f"cluster_graph_{i:02}"
    source = PRELUDE + f"""my g = sparsify {measurements(c["x"])}
my labels = {literal(c["labels"])}
my rs = {literal(list(map(float, c["resolutions"])))}
say g.weak_components.membership
say: rs.map: \\r -> g.modularity_at r labels
my pairs = g.pairwise_modularity labels
say pairs.observed
say pairs.expected
say pairs.values
say: pairs.ratio.map values
my merged = g.merge_communities {c["target"][0]} {literal(c["start"])}
say merged.membership
say merged.score
for part in g.louvain_sweep rs:
    say part.levels
    say part.scores
"""
    out = run(args, tag, source)
    expected = [c["components"], c["scores"], c["observed"], c["expected"],
                c["values"], list(map(defined, c["ratio"]))]
    close(tag, out[:6], expected)
    check_merge(tag, c, out[6], out[7])
    checked = 0
    for resolution, levels, scores in zip(c["resolutions"], out[8::2], out[9::2], strict=True):
        # R visits vertices in random order. Compare memberships only
        # for a graph of two clearly separated cliques.
        if resolution == 1 and c["partition"] is not None:
            close(tag + " partition", levels[-1], c["partition"])
        if levels[0] != list(range(len(c["x"]))):
            raise AssertionError(f"{tag} missing singleton partition")
        for old, new, prev, score in zip(levels, levels[1:], scores, scores[1:]):
            merged = dict(zip(old, new, strict=True))
            if [merged[j] for j in old] != new or len(set(new)) >= len(set(old)) or score <= prev:
                raise AssertionError(f"{tag} invalid merge {old} -> {new}")
        for labels in levels:
            if len(labels) != len(c["x"]) or list(dict.fromkeys(labels)) != list(range(len(set(labels)))):
                raise AssertionError(f"{tag} invalid vertex order {labels}")
        close(tag + " hierarchy", scores, [modularity(c["x"], z, resolution) for z in levels])
        checked += len(scores)
    return checked


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("--rscript", default="Rscript")
    parser.add_argument("--write-yu", type=Path)
    args = parser.parse_args()
    ref = json.loads(subprocess.check_output(
        [args.rscript, "--vanilla", HERE / "reference_clusters.R"], timeout=180
    ))
    outputs = sum(diagnostics(args, i, c) for i, c in enumerate(ref["cases"]))
    levels = sum(graph(args, i, c) for i, c in enumerate(ref["graphs"]))
    boundary = sum(c["balls"]["boundary"][0] for c in ref["cases"])
    print(f"{outputs} diagnostic outputs matched bluster {ref['bluster'][0]} or direct R calculations")
    print(f"{boundary} boundary pair(s) differed between closed balls and BiocNeighbors")
    print(f"{len(ref['graphs'])} graphs matched igraph {ref['igraph'][0]} and bluster")
    print(f"{levels} level scores and {len(ref['graphs'])} best merges checked independently")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Compare overlapping partitions and two-stage clustering on synthetic rows."""

import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess

from compare import HERE, close, literal, run
from compare_clusters import measurements


def vertices(parts):
    result = []
    start = 0
    for labels in parts:
        keys = list(dict.fromkeys(labels))
        result.append([start + keys.index(x) for x in labels])
        start += len(keys)
    return result


def votes(rows, labels):
    result, counts = [], []
    for row in zip(*rows, strict=True):
        table = Counter(labels[i] for i in row)
        top = max(table.values())
        winners = [key for key, n in table.items() if n == top]
        result.append(winners if len(winners) == 1 else [])
        counts.append(top)
    return result, counts, [n / len(rows) for n in counts]


def links(args, tag, case):
    parts = case["parts"]
    ids = vertices(parts)
    levels = case["levels"]
    # Reuse negative labels across partitions, and ensure that a tie
    # for maximum support cannot be confused with a particular label.
    labels = [((i * i + 3) % 5) - 2 for i in range(len(levels))]
    source = f"""use std::bioc::bluster::*
use std::bioc::ensemble::*
use std::bioc::sparse::*
my x = {literal(parts)}
my g = x.link_clusterings
say g.partition
say g.offsets
say g.levels
say g.sizes
say g.vertices
say g.counts.realize
say g.weights.realize
say: (x.link_clusterings_by link_smaller).weights.realize
say: (x.link_clusterings_by link_larger).weights.realize
my unpack(z:opt int) = case z:
    nil -> []
    just x -> [x]
my u = g.cluster_votes {literal(labels)}
say: u.labels.map unpack
say u.counts
say u.support
my v = g.cluster_consensus
say v.groups.membership
say: v.labels.map unpack
say v.counts
say v.support
"""
    result = run(args, tag, source)
    part = [i for i, xs in enumerate(parts) for _ in set(xs)]
    counts = [[0] * len(levels) for _ in levels]
    for row in zip(*ids, strict=True):
        for i in row:
            for j in row:
                if i != j:
                    counts[i][j] += 1
    close(tag + " vertices", result[:6], [part, case["offsets"], levels, case["sizes"], ids, counts])
    close(tag + " graph", result[6:9], case["matrices"])
    close(tag + " votes", result[9:12], list(votes(ids, labels)))
    close(tag + " consensus", result[13:], list(votes(ids, result[12])))
    return sum(sum(x > 0 for x in row) for row in counts) // 2


def steps(args, tag, case):
    first, second = len(case["centers"]), len(set(case["labels"]))
    source = f"""use std::bioc::ensemble::*
use std::bioc::sparse::*
use std::stats::methods::*
my x = {measurements(case["x"])}
my first rows = rows.hclust_ward.cut {first}
my second centers = centers.hclust_complete.cut {second}
my fit = x.two_step_clusters first second
say fit.first
say fit.centers
say fit.second
say fit.labels
my sparse = (sparsify x).recluster_centers fit.first second
say sparse.centers
say sparse.labels
"""
    result = run(args, tag, source)
    close(tag, result, [case[k] for k in ("first", "centers", "second", "labels", "centers", "labels")])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("--rscript", default="Rscript")
    parser.add_argument("--write-yu", type=Path)
    args = parser.parse_args()
    data = json.loads(subprocess.check_output(
        [args.rscript, "--vanilla", HERE / "reference_ensemble.R"], timeout=180
    ))
    edges = sum(links(args, f"ensemble_links_{i:02}", case) for i, case in enumerate(data["cases"]))
    print(f"{edges} links with three weights matched bluster {data['bluster'][0]}, votes verified")
    for i, case in enumerate(data["steps"]):
        steps(args, f"ensemble_steps_{i:02}", case)
    print(f"{len(data['steps'])} two-step partitions and center matrices matched TwoStepParam")


if __name__ == "__main__":
    main()

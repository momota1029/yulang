#!/usr/bin/env python3
"""Compare exact neighbor searches with BiocNeighbors and a stable full sort."""

import argparse
import json
from pathlib import Path
import random
import subprocess

from compare import HERE, close, literal, run, transpose

IMPORTS = """use std::bioc::neighbors::*
use std::bioc::delayed::*
use std::bioc::sparse::*
use std::stats::distance::*
"""


def reference_case(args, number, case):
    name = f"neighbors_{number:02}"
    metric = case["algorithm"][0]
    constructor = {
        "Euclidean": "build_index", "Manhattan": "build_index_by manhattan",
        "Cosine": "cosine_index",
    }[metric]
    k, radius = case["k"][0], case["radius"][0]
    x, q = case["input"], case["queries"]
    if case["pcs"][0]:
        # Component signs can differ across implementations. Compare
        # distances, indices and projections in the same fitted basis.
        ids = [str(i) for i in reversed(range(len(x[0])))]
        data = f"""use std::bioc::pcatools::*
my fit = pca_tools(transposed=true,rank=just 3,{literal(x)})
my x = fit.rotated
my q = fit.project_source {literal(ids)} (sparsify {literal(transpose(q)[::-1])})
"""
    else:
        source = ["delayed_rows", "sparsify", ""][number % 3]
        data = f"my x = {source} {literal(x)}\nmy q = delayed_rows {literal(q)}\n"
    code = IMPORTS + data + f"""my ref = x.{constructor}
my nearest = ref.find_knn {k}
my subset = ref.find_knn_at {k} {literal(case["ids"])}
my held = ref.query_knn {k} q
my within = ref.find_neighbors {radius}
my queryWithin = ref.query_neighbors {radius} q
my radii = {literal(case['radii'])}
my qr = {literal(case['queryRadii'])}
my each = ref.find_neighbors_each radii
my queryEach = ref.query_neighbors_each qr q
my pairs = ref.find_mutual_nn {k} {k-1} q
"""
    expected = {}
    for group in ("nearest", "subset", "held", "within", "queryWithin", "each", "queryEach"):
        for field in ("index", "distance"):
            code += f"say {group}.{field}\n"
            expected[f"{group}.{field}"] = case[group][field]
    for field, call in [
        ("kth", f"find_distance {k}"), ("queryKth", f"query_distance {k} q"),
        ("counts", f"count_neighbors {radius}"), ("queryCounts", f"count_query_neighbors {radius} q"),
        ("eachCounts", "count_neighbors_each radii"),
        ("eachQueryCounts", "count_query_neighbors_each qr q"),
    ]:
        code += f"say: ref.{call}\n"
        expected[field] = case[field]
    code += "say queryEach.neighbor_hits.subject_counts\n"
    expected["subjects"] = case["subjects"]
    actual = run(args, name, code + "say pairs.first\nsay pairs.second\n")
    for (field, ref), got in zip(expected.items(), actual[:-2], strict=True):
        close(f"{name} {field}", got, ref)
    # Some backends order mutual pairs differently within each point.
    pairs = sorted(zip(case["first"], case["second"], strict=True))
    if sorted(zip(actual[-2], actual[-1], strict=True)) != pairs:
        raise AssertionError(f"{name} mutual pairs")
    return len(expected), len(pairs)


def tied_case(args, seed, n, p):
    # Small integer coordinates give many exact ties, including ties at
    # the last retained candidate. Compare every k and both empty ends.
    rng = random.Random(seed)
    x = [[rng.randrange(-2, 3) for _ in range(p)] for _ in range(n)]
    x[-1] = x[0]
    name = f"neighbors_ties_{n}_{p}"
    ranked = [
        sorted((sum((a-b)**2 for a, b in zip(row, y)), j) for j, y in enumerate(x) if j != i)
        for i, row in enumerate(x)
    ]
    # Distances in this tie grid use the exact squared length as metric.
    # This avoids treating different floating approximations to a square
    # root as ties. A separate R comparison covers the default norm.
    code = IMPORTS + rf"""my squared (x:list float) (y:list float) =
    (0..<{p}).fold 0.0: \s i -> s+(x[i]-y[i])*(x[i]-y[i])
my ref = build_index_by squared {literal(x)}
"""
    expected = []
    for k in range(n+2):
        code += f"say: (ref.find_knn {k}).index\n"
        expected.append([[j for _, j in row[:k]] for row in ranked])
    for r in (0, 1, 4, 9, 16*p):
        code += f"say: (ref.find_neighbors {r}.0).index\n"
        expected.append([[j for d, j in row if d <= r] for row in ranked])
    actual = run(args, name, code)
    if actual != expected:
        raise AssertionError(f"{name} stable order")
    return sum(map(len, (row for group in expected for row in group)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("--rscript", default="Rscript")
    parser.add_argument("--write-yu", type=Path)
    args = parser.parse_args()
    data = json.loads(subprocess.check_output(
        [args.rscript, "--vanilla", HERE / "reference_neighbors.R"], timeout=180
    ))
    fields, pairs = zip(*(reference_case(args, i, case) for i, case in enumerate(data["cases"])))
    print(f"{sum(fields)} fields and {sum(pairs)} mutual pairs matched BiocNeighbors {data['version'][0]}")
    count = sum(tied_case(args, 71+n, n, p) for n, p in [(1, 1), (8, 1), (17, 3), (31, 5)])
    print(f"{count} tied-grid neighbor indices matched full sorts")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Compare converged exemplars with R and early messages with direct sums."""

import argparse
import json
from pathlib import Path
import subprocess

from compare import HERE, close, literal, run
from compare_clusters import measurements


def compare(args, i, case):
    tag = f"affinity_{i:02}"
    p = literal(case["preferences"]) if case["individual"][0] else (
        f"(0..<{len(case['x'])}).map: \\_ -> common"
    )
    source = f"""use std::bioc::affinity::*
my x = {measurements(case["x"])}
my s = x.affinity_similarities
my common = s.affinity_preference {case['q'][0]}
my p = {p}
my result = s.affinity_with 0.75 12 220 p
say result.preferences
say result.converged
say result.iterations
case result.fit:
    nil -> builtin::abort "no exemplars"
    just f ->
        say f.exemplars
        say f.representatives
        say [f.data_score,f.preference_score,f.net_similarity]
        say f.labels
        say f.sizes
"""
    centers = case["exemplars"]
    refs = case["representatives"]
    labels = [centers.index(c) for c in refs]
    sizes = [refs.count(c) for c in centers]
    expected = [case["preferences"], True, case["iterations"][0], centers, refs,
                case["scores"], labels, sizes]
    actual = run(args, tag, source)
    close(tag, actual, expected)
    print(tag, "matched", len(centers), "exemplars in", actual[2], "iterations")


def messages(s, steps, damping):
    # Recompute each excluded maximum and sum from scratch. The production
    # code uses the two largest entries and one sum per column instead.
    points = range(len(s))
    r = [[0.0 for _ in points] for _ in points]
    a = [[0.0 for _ in points] for _ in points]
    for _ in range(steps):
        for i in points:
            for j in points:
                rival = max(a[i][k] + s[i][k] for k in points if k != j)
                r[i][j] = damping * r[i][j] + (1 - damping) * (s[i][j] - rival)
        for i in points:
            for j in points:
                support = sum(max(0.0, r[k][j]) for k in points if k not in (i, j))
                value = support if i == j else min(0.0, r[j][j] + support)
                a[i][j] = damping * a[i][j] + (1 - damping) * value
    return [r[i][i] + a[i][i] for i in points]


def trace(args):
    # Asymmetry, repeated maxima, two-way competition, individual preferences.
    tables = [
        [[1, 2], [0, -4]],
        [[0, 1, 1], [1, 2, -3], [4, 4, -1]],
        [[2, 3, 4, 2], [6, 1, -3, 1], [-4, 1, 2, -1], [-9, 5, 4, 8]],
        [[0, 3, 3, 3, 4], [1, -4, 0, 5, 5], [1, 0, -4, 2, 3],
         [1, 3, -1, -1, 0], [1, 2, 1, 1, 0]],
    ]
    steps = [1, 2, 3, 5, 10]
    source = """use std::bioc::affinity::*
my inspect s p damping =
    for n in [1,2,3,5,10]:
        my model = s.affinity_with damping 20 n p
        say model.evidence
        say model.candidates
        say model.converged
"""
    expected = []
    for table in tables:
        prefs = [float(row[i]) for i, row in enumerate(table)]
        # The input diagonal must have no effect once preferences are set.
        raw = [[-103 if i == j else v for j, v in enumerate(row)] for i, row in enumerate(table)]
        for damping in [0.5, 0.875]:
            source += f"inspect {measurements(raw)} {literal(prefs)} {damping}\n"
            for n in steps:
                scores = messages(table, n, damping)
                expected += [scores, [i for i, v in enumerate(scores) if v > 0], False]
    close("message trace", run(args, "affinity_trace", source), expected)
    print(len(expected) // 3, "evidence vectors and candidate sets matched direct messages")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("--rscript", default="Rscript")
    parser.add_argument("--write-yu", type=Path)
    args = parser.parse_args()
    data = json.loads(subprocess.check_output(
        [args.rscript, "--vanilla", HERE / "reference_affinity.R"], timeout=180
    ))
    for i, case in enumerate(data["cases"]):
        compare(args, i, case)
    print(len(data["cases"]), "partitions matched apcluster", data["package"][0])
    trace(args)


if __name__ == "__main__":
    main()

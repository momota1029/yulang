#!/usr/bin/env python3
"""Compare Walktrap merge histories and partitions of neighborhood graphs."""

import argparse
import json
from pathlib import Path
import subprocess

from compare import HERE, close, run
from compare_clusters import measurements
from check_walktrap import USE, labels, verify, modularity, dense, candidates


def compare_graph(args, i, case):
    tag = f"walktrap_graph_{i:02d}"
    a, steps = case["a"], case["steps"][0]
    source = USE + f"inspect {steps} (sparsify {measurements(a)})\n"
    result = run(args, tag, source)
    verify(tag, a, steps, result)
    _, best, scores, _, _, _, *cuts = result
    reference = [labels(cut) for cut in case["cuts"]]
    same = sum(x == y for x, y in zip(cuts, reference, strict=True))
    match = best == labels(case["best"])
    # Do not accept a discrepancy just because the two libraries disagree.
    # Check the modularity of each R cut on the original input. At the
    # first different merge, compare both choices to all neighboring pairs.
    for j, (cut, score) in enumerate(zip(reference, case["scores"], strict=True)):
        groups = [[i for i, v in enumerate(cut) if v == k] for k in range(max(cut) + 1)]
        close(tag + " R modularity", score, modularity(a, groups))
        if cut == cuts[j]:
            close(tag + " common score", scores[j], score)
    if same != len(cuts):
        prob, metric = dense(a, steps)
        first = next(j for j, cut in enumerate(reference) if cut != cuts[j])
        prior = reference[first - 1]
        groups = {k: [i for i, v in enumerate(prior) if v == k] for k in set(prior)}
        pairs = dict(candidates(a, prob, metric, groups))

        def joined(cut):
            pair, = [key for key in pairs if len({cut[groups[k][0]] for k in key}) == 1]
            return pairs[pair]

        chosen, other = joined(cuts[first]), joined(reference[first])
        close(tag + " Yulang minimum", chosen, min(pairs.values()))
        print(tag, f"merge {first} costs: Yulang {chosen:.10g}, R {other:.10g}, same best {match}")
    else:
        close(tag + " best", best, labels(case["best"]))
    return len(cuts), same, int(match)


def compare_points(args, i, case):
    tag = f"walktrap_neighbors_{i:02d}"
    source = USE + f"""my x = {measurements(case["x"])}
my k = {case["k"][0]}
my show_groups (fit:walktrap_result) =
    say fit.membership
    say fit.score
show_groups (x.knn_clusters k)
show_groups (x.snn_clusters k)
show_groups (x.snn_clusters_by snn_jaccard k)
"""
    out = run(args, tag, source)
    for index, (name, answer) in enumerate(zip(
        ("knn", "rank", "jaccard"), case["results"], strict=True
    )):
        group, score = out[2 * index:2 * index + 2]
        close(tag + " " + name, group, labels(answer["groups"]))
        close(tag + " " + name, score, answer["score"][0])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("--rscript", default="Rscript")
    parser.add_argument("--write-yu", type=Path)
    args = parser.parse_args()
    data = json.loads(subprocess.check_output(
        [args.rscript, "--vanilla", HERE / "reference_walktrap.R"], timeout=180
    ))
    history = [compare_graph(args, i, case) for i, case in enumerate(data["graphs"])]
    counts, same, matched = map(sum, zip(*history, strict=True))
    print(f"{same}/{counts} cuts and scores, {matched}/{len(history)} selected partitions "
          f"matched igraph {data['igraph'][0]}")
    # For these inputs only a subset of the 19-vertex histories can diverge.
    for case, (total, identical, best) in zip(data["graphs"], history, strict=True):
        if len(case["a"]) < 19 or case["steps"] == [1]:
            assert total == identical and best
    for i, case in enumerate(data["neighbors"]):
        compare_points(args, i, case)
    print(3 * len(data["neighbors"]), "partitions matched bluster", data["bluster"][0])


if __name__ == "__main__":
    main()

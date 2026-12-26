#!/usr/bin/env python3
"""Check PAM swaps and CLARA samples against R and exhaustive candidate costs."""

import argparse
import json
import math
from pathlib import Path
import subprocess

from compare import HERE, close, literal, run
from compare_clusters import measurements


def fit_program(case):
    k = case["k"][0]
    n = len(case["x"])
    sample = case["trial"]["sample"]
    return f"""use std::stats::medoids::*
use std::stats::distance::*
use std::bioc::stability::*
my x = {measurements(case["x"])}
my init = {literal(case["initial"])}
my metric = precomputed {measurements(case["distances"])}
my report (fit:medoid_fit) =
    say fit.medoids
    say fit.labels
    say fit.distances
    say fit.objective
    say fit.history
my best = pam {k} x
report best
report: pam_distances_from init metric
report: pam_distances {k} (with_metric manhattan x)
my all = clara 71 3 {n} {k} x
report all.fit
my partial = clara_samples {k} [{literal(sample)}] x
report partial.fit
say: partial.local_fit.medoid_values partial.sample
my seeded = clara_distances 901 5 {len(sample)} {k} metric
say seeded.scores
say seeded.seed
say seeded.selected
say seeded.sample
report seeded.fit
my divide count pts = (pam count pts).labels
say: (x.cluster_sweep [{k}] divide).partitions[0]
"""


def objective(x, centers):
    return math.fsum(min(row[m] for m in centers) for row in x) / len(x)


def brute(x, k, first=None):
    # Compute every candidate from scratch. No cached owners or runner-up
    # distances are shared with the packed SWAP implementation.
    ids = range(len(x))
    centers = list(first or ())
    while len(centers) < k:
        centers.append(min((i for i in ids if i not in centers),
                           key=lambda i: (objective(x, centers + [i]), -i)))
    scores = [objective(x, centers)]
    while True:
        candidates = [(objective(x, centers[:j] + [i] + centers[j+1:]), i, j)
                      for i in ids if i not in centers for j in range(k)]
        if not candidates:
            break
        cost, incoming, outgoing = min(candidates)
        if cost >= scores[-1]:
            break
        centers[outgoing] = incoming
        scores.append(cost)
    return centers, scores


def sample(seed, n, size, kept):
    # The population excludes the current best medoids. Use an actual list
    # of the remaining indices rather than expanding ranks past reservations.
    pool = [i for i in range(n) if i not in kept]
    ids = list(kept)
    while len(ids) < size:
        bound = 2147483646 // len(pool) * len(pool)
        seed = (seed * 16807) % 2147483647
        while seed > bound:
            seed = (seed * 16807) % 2147483647
        i = (seed - 1) % len(pool)
        ids.append(pool[i])
        pool[i] = pool[-1]
        pool.pop()
    return seed, sorted(ids)


def trials(x, k, width, times, seed):
    best, kept, scores = [], [], []
    for i in range(times):
        seed, ids = sample(seed, len(x), width, kept)
        table = [[x[a][b] for b in ids] for a in ids]
        centers, _ = brute(table, k)
        centers = [ids[j] for j in centers]
        cost = objective(x, centers)
        if not scores or cost < min(scores):
            best, kept = ids, centers
        scores.append(cost)
    return scores, seed, scores.index(min(scores)), best, sorted(kept)


def check(args, i, case):
    tag = f"medoids_{i:02}"
    result = run(args, tag, fit_program(case))
    assert len(result) == 36
    table = case["distances"]
    k = case["k"][0]
    for start, name in enumerate(("pam", "from", "city", "all", "trial")):
        at = 5 * start
        medoids, labels, distances, cost, history = result[at:at+5]
        expected = case[name]
        close(tag + " " + name, [medoids, labels, cost],
              [expected["medoids"], expected["labels"], expected["objective"][0]])
        if name in ("pam", "from"):
            close(tag + " distances", distances, expected["distances"])
            initial = None if name == "pam" else case["initial"]
            ref, scores = brute(table, k, initial)
            close(tag + " brute", sorted(medoids), sorted(ref))
            close(tag + " steps", history, scores)
    close(tag + " build", result[4][0], case["build"][0])
    close(tag + " sample IDs", sorted(result[25]), sorted(case["trial"]["local"]))
    close(tag + " sample cost", result[23], case["trial"]["full"][0])
    expected = trials(table, k, len(case["trial"]["sample"]), 5, 901)
    close(tag + " CLARA", result[26:30] + [sorted(result[30])], list(expected))
    close(tag + " full cost", result[33], min(expected[0]))
    close(tag + " sweep", result[35], result[1])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("--rscript", default="Rscript")
    parser.add_argument("--write-yu", type=Path)
    args = parser.parse_args()
    data = json.loads(subprocess.check_output(
        [args.rscript, "--vanilla", HERE / "reference_medoids.R"], timeout=180
    ))
    for i, case in enumerate(data["cases"]):
        check(args, i, case)
    n = len(data["cases"])
    print(f"{n * 5} fits matched cluster {data['cluster'][0]} and bluster {data['bluster'][0]}")
    print(f"{2*n} swap histories and {5*n} CLARA sample scores matched exhaustive recomputation")


if __name__ == "__main__":
    main()

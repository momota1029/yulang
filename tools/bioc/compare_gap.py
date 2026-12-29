#!/usr/bin/env python3
"""Validate Gap curves and five count rules with R, NumPy and SciPy."""

import argparse
from itertools import combinations
import json
import math
from pathlib import Path
import subprocess

import numpy as np
from scipy.cluster.hierarchy import cut_tree, linkage

from compare import HERE, close, literal, run
from compare_clusters import measurements


HEADER = """use std::stats::gap::*
use std::stats::cluster::*
my split k x = (hclust_ward x).cut k
my counts(g:gap_choices) = [g.first,g.largest,g.first_se,g.global_se,g.tibshirani]
my report(t:gap_result) =
    say t.log_w
    say t.expected
    say t.gaps
    say t.errors
    say t.simulations
    say: counts t.selected
    say: counts (t.gap_choice 0.0)
    say: counts (t.gap_choice 1.75)
"""


def ward_curve(x, power, limit):
    tree = linkage(x, method="ward")
    out = []
    for k in range(1, limit + 1):
        parts = cut_tree(tree, n_clusters=k).ravel()
        terms = []
        for group in range(k):
            members = np.flatnonzero(parts == group)
            terms.extend(math.dist(x[i], x[j])**power / len(members)
                         for i, j in combinations(members, 2))
        out.append(math.log(0.5 * math.fsum(terms)))
    return out


def shared(args, i, case):
    k, power = case["k"][0], case["power"][0]
    samples = ",".join(map(measurements, case["samples"]))
    program = HEADER + f"""my x = {measurements(case["x"])}
my ref = [{samples}]
my goal = gap_from_samples {power} {k} split ref x
report goal
my again = gap_summary goal.log_w goal.simulations
say again.errors
"""
    tag = f"gap_r_{i}"
    out = run(args, tag, program)
    curves = [ward_curve(x, power, k) for x in case["samples"]]
    zero, one, larger = case["choices"]
    close(tag, out, [*case["scores"], curves, one, zero, larger, case["scores"][3]])


def selectors(args, extra):
    lines = []
    for case in extra:
        gaps = literal(list(map(float, case["gaps"])))
        errors = literal(list(map(float, case["errors"])))
        s = float(case["multiplier"][0])
        lines.append(f"say: counts (gap_select {s} {gaps} {errors})")
    out = run(args, "gap_select", HEADER + "\n".join(lines) + "\n")
    close("maxSE", out, [case["counts"] for case in extra])


def simulate(x, seed, b, axes):
    # Match the public generator used by runif. Reconstruct the PCA box
    # independently, aligning signs only. No fitted scores are reused.
    n, p = x.shape
    if len(axes):
        loc = x.mean(axis=0)
        u, s, vt = np.linalg.svd(x - loc, full_matrices=False)
        rank = np.count_nonzero(s > s[0]*max(x.shape)*np.finfo(float).eps)
        vt = vt[:rank].copy()
        vt *= np.sign(np.sum(axes*vt, axis=1))[:, None]
        close("PCA axes", axes.tolist(), vt.tolist())
        scores = (x - loc) @ vt.T
    else:
        vt = np.eye(p)
        loc = np.zeros(p)
        scores = x
    lo, hi = scores.min(axis=0), scores.max(axis=0)
    samples = []
    for _ in range(b):
        values = []
        for _ in range(n*len(lo)):
            seed = (16807*seed) % 2147483647
            values.append(seed / 2147483647)
        z = lo + np.reshape(values, (-1, n)).T * (hi-lo)
        samples.append(z @ vt + loc)
    return samples, seed


def generated(args, i, x, pca):
    seed, b, k = 827 + i, 4, 3
    box = "gap_pca_box" if pca else "gap_box"
    fit = "gap_statistic" if pca else "gap_original"
    tag = f"gap_sample_{i}_{int(pca)}"
    program = HEADER + f"""my x = {measurements(x)}
my box = {box} x
say box.axes
my a = gap_sample {seed} box
say a.values
say: (box.gap_sample a.seed).values
my g = {fit} {seed} {b} 2 {k} split x
say g.simulations
say g.gaps
say g.errors
my state(value:opt int) = case value:
    nil -> 0
    just q -> q
say: state g.seed
"""
    result = run(args, tag, program)
    axes = np.array(result[0])
    if pca != bool(len(axes)):
        raise AssertionError(f"{tag}: wrong kind of reference box")
    samples, final = simulate(x, seed, b, axes)
    curves = [ward_curve(v, 2, k) for v in samples]
    gaps = np.mean(curves, axis=0) - ward_curve(x, 2, k)
    err = np.std(curves, axis=0, ddof=1) * math.sqrt(1 + 1/b)
    close(tag, result[1:], [samples[0].tolist(), samples[1].tolist(), curves,
                             gaps.tolist(), err.tolist(), final])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("--rscript", default="Rscript")
    parser.add_argument("--write-yu", type=Path)
    args = parser.parse_args()
    data = json.loads(subprocess.check_output(
        [args.rscript, "--vanilla", HERE / "reference_gap.R"], timeout=180
    ))
    for i, case in enumerate(data["cases"]):
        shared(args, i, case)
    selectors(args, data["extra"])
    refs = sum(len(z["samples"]) for z in data["cases"])
    choices = 5 * (3*len(data["cases"]) + len(data["extra"]))
    print(f"{len(data['cases'])} Gap tables, {refs} draws and {choices} count choices "
          f"matched cluster {data['cluster'][0]} with Ward cuts")
    rng = np.random.default_rng(184)
    examples = [rng.normal(size=(9, 2)), rng.normal(size=(7, 9)),
                rng.normal(size=(10, 1)) @ np.array([[1., 3., -1., 0.]])]
    for i, x in enumerate(examples):
        for pca in [False, True]:
            generated(args, i, x, pca)
    print("6 generated fits, 24 reference curves and final states matched NumPy and SciPy")


if __name__ == "__main__":
    main()

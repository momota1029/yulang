#!/usr/bin/env python3
"""Check PCoA spectra, geometry, negative axes, stresses and new points."""

import argparse
import json
from pathlib import Path
import subprocess

import numpy as np
from scipy.spatial.distance import pdist, squareform

from compare import HERE, close, literal, run
from compare_clusters import measurements


def program(case):
    k = case["k"][0]
    return f"""use std::stats::distance::*
use std::stats::ordination::*
my d = precomputed {measurements(case["distance"])}
my novel = {measurements(case["extra"])}
my w = {literal(list(map(float, case["weights"])))}
my report(f:pcoa_fit) =
    say f.eigenvalues
    say f.coordinates
    say f.negative_coordinates
    say f.shares
    say [f.positive,f.negative,f.dimensions]
    say [f.goodness,f.positive_goodness,f.correction,f.stress,f.corrected_stress]
    say f.pcoa_distances
    say: f.pcoa_residuals d
    say: f.project_pcoa novel
    my ranking = pcoa_discrepancies d f
    say: ranking.map: \\p -> [p.first,p.second]
    say: ranking.map: \\p -> p.residual
report: pcoa {k} d
report: pcoa_lingoes {k} d
report: weighted_pcoa w {k} d
report: weighted_pcoa_lingoes w {k} d
"""


def check_fit(tag, out, case, h):
    goal = case["fits"][h]
    values, x, negative, ratios, shape, diagnostics, actual, residuals, new, order, errors = out
    k = case["k"][0]
    d = np.array(case["distance"])
    n = len(d)
    w = np.ones(n) if h < 2 else np.array(case["weights"])
    q = w / sum(w)
    ac = goal["correction"][0]
    g = np.array(goal["kernel"])
    eig = np.array(goal["eigen"])
    projected = np.array(x)
    neg = np.array(negative)
    close(tag + " signs", shape, [int(sum(eig > 0)), int(sum(eig < 0)), k])
    close(tag + " spectrum", values, eig.tolist())
    close(tag + " Gram", (projected @ projected.T).tolist(), g.tolist())
    close(tag + " shares", ratios, (eig[:k]/eig[eig>0].sum()).tolist())
    target = np.sqrt(d*d+2*ac*(1-np.eye(n)))
    dist = squareform(pdist(projected))
    stress = np.linalg.norm(dist-d)/np.linalg.norm(d)
    corrected = np.linalg.norm(dist-target)/np.linalg.norm(target)
    close(tag + " fit", diagnostics, [*goal["gof"], ac, stress, corrected])
    close(tag + " distances", actual, dist.tolist())
    close(tag + " residuals", residuals, (d-dist)[np.triu_indices(n,1)].tolist())
    pairs = list(zip(*np.triu_indices(n,1)))
    ranking = sorted(range(len(pairs)), key=lambda i: -abs(residuals[i]))
    if [tuple(pair) for pair in order] != [pairs[i] for i in ranking]:
        raise AssertionError(f"{tag}: discrepancy order or point IDs")
    close(tag + " ranked", errors, [residuals[i] for i in ranking])
    # Form the matrix using explicit weighted centering operators.
    center = np.eye(n) - np.outer(np.ones(n), q)
    kernel = -0.5 * center @ np.square(target) @ center.T
    root = np.diag(np.sqrt(w))
    spectrum, axes = np.linalg.eigh(root @ kernel @ root)
    inv = np.diag(1/np.sqrt(w))
    neg_kernel = inv @ axes @ np.diag(np.maximum(0.,-spectrum)) @ axes.T @ inv
    close(tag + " imaginary", (neg @ neg.T).tolist(), neg_kernel.tolist())
    # Compute the cross Gram matrix against *all* training points,
    # then solve for scores on their displayed orthogonal axes.
    squared = np.square(case["extra"]) + 2*ac
    row_means = np.square(target) @ q
    cross = -0.5 * (squared - (squared @ q)[:,None] - row_means + row_means @ q)
    expected = (cross * w) @ projected / eig[:k]
    close(tag + " projection", new, expected.tolist())
    np.testing.assert_allclose(q @ projected, np.zeros(k), atol=2e-12)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("--rscript", default="Rscript")
    parser.add_argument("--write-yu", type=Path)
    args = parser.parse_args()
    data = json.loads(subprocess.check_output(
        [args.rscript, "--vanilla", HERE / "reference_ordination.R"], timeout=180
    ))
    for i, case in enumerate(data["cases"]):
        name = f"pcoa_{i}"
        out = run(args, name, program(case))
        if len(out) != 44:
            raise AssertionError(f"{name}: incomplete output")
        for mode in range(4):
            check_fit(f"{name} fit {mode}", out[mode*11:mode*11+11], case, mode)
    n = len(data["cases"])
    print(f"{n} cmdscale and {4*n} vegan {data['vegan'][0]} wcmdscale fits matched")
    print(f"{12*n} supplementary points, negative axes and two stresses matched NumPy/SciPy")


if __name__ == "__main__":
    main()

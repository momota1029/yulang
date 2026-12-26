#!/usr/bin/env python3
"""Validate exact t-SNE probabilities, derivatives and updates on fixed maps."""

import argparse
import json
from pathlib import Path
import subprocess

import numpy as np
from scipy.optimize import brentq
from scipy.spatial.distance import pdist, squareform
from scipy.special import rel_entr, softmax
from scipy.stats import entropy

from compare import HERE, close, run
from compare_clusters import measurements


def program(case):
    target, warmup = case["target"][0], case["warmup"][0]
    return f"""use std::bioc::tsne::*
use std::stats::distance::*
my x = {measurements(case["x"])}
my start = {measurements(case["initial"])}
my a = x.tsne_probabilities {target}
my metric = with_metric euclidean x
my p = metric.tsne_probabilities_distances {target}
say a.tsne_matrix
say p.tsne_matrix
say a.effective
my sigma value =
    case value:
        just s -> s
        nil -> builtin::abort "unexpected uniform conditional"
say: a.bandwidths.map sigma
say start.student_probabilities
my check = a.tsne_objective start
say check.contributions
say check.gradient
say check.cost
my plan = tsne_options(learning_rate=0.5,exaggeration=3.0,momentum=0.4,final_momentum=0.7,{warmup})
my first = a.tsne_from plan 1 start
say first.coordinates
my fit = first.resume_tsne 5
say fit.coordinates
say fit.velocity
say fit.gains
say fit.cost
my other = a.tsne_from plan 6 start
say: fit.coordinates == other.coordinates and fit.gains == other.gains and fit.velocity == other.velocity
"""


def probabilities(x, target, neighbors=None):
    dist = squareform(pdist(x, metric="sqeuclidean"))
    cond = np.zeros_like(dist)
    sigma = []
    for i, row in enumerate(dist):
        keep = np.arange(len(row)) != i
        if neighbors is not None:
            ids = np.flatnonzero(keep)
            keep = ids[np.argsort(row[ids], kind="stable")[:neighbors]]

        def objective(beta):
            return entropy(softmax(-beta*row[keep])) - np.log(target)

        beta = brentq(objective, 0., 1.e6, xtol=1.e-15)
        cond[i, keep] = softmax(-beta*row[keep])
        sigma.append(np.sqrt(.5/beta))
    return (cond + cond.T)/(2*len(x)), sigma


def objective(p, y, strength=1.):
    kernel = 1./(1. + squareform(pdist(y, metric="sqeuclidean")))
    np.fill_diagonal(kernel, 0.)
    q = kernel/kernel.sum()
    costs = rel_entr(p, q).sum(axis=1)
    weights = (strength*p - q)*kernel
    gradient = 4*(np.diag(weights.sum(axis=1)) - weights) @ y
    return q, costs, gradient


def finite_difference(p, y):
    # Central differences at every coordinate of the initial layout.
    delta = 1.e-5
    result = np.empty_like(y)
    for at in np.ndindex(y.shape):
        h = np.zeros_like(y)
        h[at] = delta
        hi = objective(p, y+h)[1].sum()
        lo = objective(p, y-h)[1].sum()
        result[at] = (hi - lo)/(2*delta)
    return result


def iterations(p, initial, warmup):
    y = initial.copy()
    velocity = np.zeros_like(y)
    gains = np.ones_like(y)
    for i in range(6):
        g = objective(p, y, 3. if i < warmup else 1.)[2]
        gains = np.where(np.sign(g) == np.sign(velocity), .8*gains, gains+.2).clip(min=.01)
        velocity = (.4 if i < warmup else .7)*velocity - .5*gains*g
        y = y + velocity
        y -= y.mean(axis=0)
        if i == 0:
            first = y.copy()
    return [first.tolist(), y.tolist(), velocity.ravel().tolist(), gains.ravel().tolist(),
            objective(p, y)[1].sum(), True]


def check_case(args, label, case):
    x, y = np.array(case["x"]), np.array(case["initial"])
    target = case["target"][0]
    out = run(args, label, program(case))
    p, sigma = probabilities(x, target)
    q, costs, gradient = objective(p, y)
    close(label + " affinities", out[:4], [p.tolist(), p.tolist(), [target]*len(x), sigma])
    close(label + " KL", out[4:8], [q.tolist(), costs.tolist(), gradient.tolist(), costs.sum()])
    np.testing.assert_allclose(out[6], finite_difference(p, y), atol=2.e-10, rtol=1.e-7, err_msg=label)
    close(label + " optimizer", out[8:], iterations(p, y, case["warmup"][0]))
    # Rtsne's stopping tolerance in the entropy search is 1e-5.
    errors = np.abs(np.array(out[8:10])-np.array([case["first"], case["final"]]))
    if errors.max() > 1.e-5:
        raise AssertionError(f"{label} Rtsne update error {errors.max():.3g}")
    return y.size, errors.max()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("--rscript", default="Rscript")
    parser.add_argument("--write-yu", type=Path)
    args = parser.parse_args()
    data = json.loads(subprocess.check_output(
        [args.rscript, "--vanilla", HERE / "reference_tsne.R"], timeout=180
    ))
    checks = [check_case(args, f"tsne_{i}", case) for i, case in enumerate(data["cases"])]
    print(f"{len(checks)} exact t-SNE fits, affinities and updates matched NumPy/SciPy")
    print(f"{sum(n for n, _ in checks)} gradient entries matched central differences")
    print(f"Rtsne {data['version'][0]} steps 1 and 6, maximum error {max(e for _, e in checks):.3g}")


if __name__ == "__main__":
    main()

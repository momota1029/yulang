#!/usr/bin/env python3
"""Check count mixtures against R and an independent SciPy objective."""

import argparse
import json
from pathlib import Path
import subprocess

import numpy as np
import scipy
from scipy.special import digamma, logsumexp, polygamma
from scipy.stats import dirichlet_multinomial, gamma

from compare import HERE, close, literal, run


def reference(x, weights, alpha):
    """Recompute posterior probabilities, gradient and dense conditional blocks."""
    n, p = x.shape
    k = len(weights)
    total = x.sum(axis=1)
    joint = np.column_stack([
        dirichlet_multinomial.logpmf(x, a, total) + np.log(w)
        for w, a in zip(weights, alpha, strict=True)
    ])
    log_prob = logsumexp(joint, axis=1)
    r = np.exp(joint - log_prob[:, None])
    ll = log_prob.sum()
    nle = -ll - gamma.logpdf(alpha, a=1.1, scale=10).sum()
    dim = k * (p + 1) - 1
    scores = [ll, nle, nle + dim, nle + 0.5 * dim * np.log(n)]
    # Use k-1 weights, eliminating the last one by the unit-sum constraint.
    diagonal = r.sum(axis=0) / weights**2
    block = np.diag(diagonal[:-1]) + diagonal[-1]
    det = np.linalg.slogdet(block)
    logdet = det.logabsdet
    grad = []
    for a, z in zip(alpha, r.T, strict=True):
        mass = a.sum()
        g = z @ (digamma(x + a) - digamma(a))
        g -= z @ (digamma(total + mass) - digamma(mass))
        g += 0.1 / a - 0.1
        grad.extend(a * g)
        diag = z @ (polygamma(1, a) - polygamma(1, x + a)) + 0.1 / a**2
        shared = z @ (polygamma(1, mass) - polygamma(1, total + mass))
        h = np.outer(a, a) * (np.diag(diag) - shared) - np.diag(g * a)
        np.linalg.cholesky(h)
        logdet += np.linalg.slogdet(h).logabsdet
    scores.append(nle + 0.5 * (logdet - dim * np.log(2 * np.pi)))
    return r, log_prob, scores, np.array(grad)


OUTPUT = """my criteria_values (s:dmm_criteria) =
    my laplace = case s.laplace:
        nil -> builtin::abort "expected a positive determinant"
        just v -> v
    [s.log_likelihood,s.nle,s.aic,s.bic,laplace]
my f = x.fit_dmm_from 150 1.0e-8 start
say f.converged
say f.model.weights
say f.model.alpha
say f.labels
say f.posterior
say (criteria_values f.scores)
say (x.predict_dmm f.model).log_prob
"""


def verify(tag, x, result):
    converged, w, a, labels, posterior, values, log_prob = result
    if not converged:
        raise AssertionError(f"{tag}: no convergence")
    w, a = np.array(w), np.array(a)
    r, lp, scores, grad = reference(x, w, a)
    close(tag + " labels", labels, r.argmax(axis=1).tolist())
    close(tag + " posterior", posterior, r.tolist())
    close(tag + " log_prob", log_prob, lp.tolist())
    close(tag + " scores", values, scores)
    np.testing.assert_allclose(w, r.mean(axis=0), atol=3e-8, rtol=0)
    np.testing.assert_allclose(grad, 0.0, atol=2e-6, rtol=0)
    print(tag, "NLE", round(values[1], 8), "max |gradient|", f"{abs(grad).max():.3g}")


def compare(args, data, case):
    w = np.array(case["weights"], dtype=float)
    k = len(w)
    tag = f"dmm_ref_{k}"
    x = np.array(data["x"])
    src = f"""use std::bioc::dmm::*
my x = {literal(data["x"])}
my start = count_mixture {literal(w.tolist())} {literal(case["alpha"])}
my r = x.predict_dmm start
my s = x.score_dmm start
say r.labels
say r.posterior
say r.log_prob
say [s.nle,s.aic,s.bic]
case s.laplace:
    nil -> builtin::abort "expected information at R estimates"
    just v -> say v
"""
    out = run(args, tag, src + OUTPUT)
    close(tag, out[:4], [case[key] for key in ("labels", "posterior", "log_prob", "criteria")])
    _, _, scores, _ = reference(x, w, np.array(case["alpha"]))
    close(tag + " conditional Laplace", out[4], scores[-1])
    fitted = out[5:]
    verify(tag, x, fitted)
    # Restart at the R estimates. Both stopping criteria and initialization
    # can affect a mixture fit, so only require improvement and aligned labels.
    close(tag + " fitted labels", fitted[3], case["labels"])
    if fitted[5][1] > case["criteria"][0] + 1e-9:
        raise AssertionError(f"{tag}: restarting raised NLE")
    if k == 1:
        np.testing.assert_allclose(fitted[5][-1], case["laplace"][0], atol=2e-5, rtol=0)


def held_out(args):
    # The mean posterior and supplied weights are deliberately different.
    table = [[2, 1], [1, 2], [5, 1], [20, 5], [0, 0]]
    src = f"""use std::bioc::dmm::*
my x = {literal(table)}
my m = count_mixture [9.0,1.0] [[1.0,1.0],[1.0,3.0]]
my s = x.score_dmm m
case s.laplace:
    nil -> builtin::abort "expected positive curvature"
    just v -> say v
"""
    r, _, scores, _ = reference(np.array(table), np.array([0.9, 0.1]),
                                np.array([[1., 1.], [1., 3.]]))
    assert abs(r[:, 0].mean() - 0.9) > 0.01
    close("held out", run(args, "dmm_held_out", src), [scores[-1]])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("--rscript", default="Rscript")
    parser.add_argument("--write-yu", type=Path)
    args = parser.parse_args()
    data = json.loads(subprocess.check_output(
        [args.rscript, "--vanilla", HERE / "reference_dmm.R"], timeout=180
    ))
    for case in data["cases"]:
        compare(args, data, case)
    print("DirichletMultinomial", data["package"][0], "parameters, log masses, NLE, AIC, BIC")
    held_out(args)
    # Exercise k-means++ starts, both sides of the cache cutoff, a row
    # with no observations, and one unobserved category in every group.
    for i, (table, k, seed) in enumerate([
        (data["x"], 3, 39),
        ([[268, 91, 1], [48, 700, 0], [0, 808, 4], [9, 2000, 8],
          [400, 218, 1], [800, 6, 0]], 2, 18),
        ([[256, 0, 0], [257, 0, 0], [0, 2, 0], [0, 0, 0], [21, 46, 0]], 1, 18),
        ([[1, 2], [5, 8], [7, 9], [10, 11]], 1, 11),
    ]):
        tag = f"dmm_seeded_{i}"
        src = f"""use std::bioc::dmm::*
my x = {literal(table)}
my start = x.dmm_start {seed} {k}
"""
        verify(tag, np.array(table), run(args, tag, src + OUTPUT))
    print("SciPy", scipy.__version__, "stationarity, PMFs and dense conditional Laplace terms")


if __name__ == "__main__":
    main()

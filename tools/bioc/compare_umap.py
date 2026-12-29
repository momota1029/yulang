#!/usr/bin/env python3
"""Check UMAP graph construction, layouts and projections on synthetic paths."""

import argparse
import json
from pathlib import Path
import subprocess

import numpy as np
from scipy.optimize import brentq, least_squares
from scipy.spatial.distance import cdist

from compare import HERE, close, run
from compare_clusters import measurements


def program(case):
    k, level, mix, minimum, spread = [
        case[key][0] for key in ("k", "connectivity", "mix", "minimum", "spread")
    ]
    return f"""use std::bioc::umap::*
use std::bioc::neighbors::*
use std::bioc::delayed::*
use std::bioc::sparse::*
my x = {measurements(case["x"])}
my extra = {measurements(case["query"])}
my initial = {measurements(case["initial"])}
my tree = x.kd_index
my g = tree.umap_graph_by {level} {mix} {k}
my links = tree.query_knn {k} extra
my q = g.umap_query_links links
my plan = umap_options(spread={spread},learning_rate=0.07,negative_sample_rate=3,repulsion=0.6,{minimum})
my c = plan.curve
say [c.a,c.b]
my show_links (a:umap_links) =
    say a.index
    say a.rho
    say a.sigma
    say a.weights
    say a.mass
show_links g.links
show_links q
say g.graph.realize
my axes = g.umap_spectral 2
say axes.values
say axes.residuals
say axes.coordinates
my start = g.umap_from plan 127 0 initial
say: start.umap_barycenters links
my fit = g.umap_from plan 127 5 initial
say fit.coordinates
say [fit.seed,fit.updates,fit.draws]
my novel = fit.project_umap_neighbors 128 4 links
say novel.coordinates
say [novel.seed,novel.updates,novel.draws]
say: fit.coordinates == (g.umap_from plan 127 5 initial).coordinates
"""


def curve(minimum, spread):
    x = np.linspace(0., 3*spread, 300)
    target = np.exp(np.minimum(0., (minimum-x)/spread))
    fit = least_squares(lambda ab: 1./(1.+ab[0]*x**(2*ab[1])) - target, [1., 1.],
                        bounds=(1.e-12, np.inf), gtol=1.e-13, ftol=1.e-13, xtol=1.e-13)
    if not fit.success:
        raise AssertionError(fit.message)
    return fit.x


def smooth(points, x, k, level, train):
    dist = cdist(points, x)
    indices = np.argsort(dist, axis=1, kind="stable")[:, int(train):k]
    distances = np.take_along_axis(dist, indices, axis=1)
    widths, offsets, weights = [], [], []
    target = np.log2(k)
    connectivity = level if train else max(0., level-1.)
    for row in distances:
        positive = row[row > 0.]
        rho = np.interp(connectivity, np.arange(len(positive)+1), np.r_[0., positive])
        offsets.append(rho)
        delta = np.maximum(0., row-rho)
        sample = delta[int(not train):]
        sigma = brentq(lambda s: np.exp(-sample/s).sum()-target, 1.e-15, 1.e8, xtol=1.e-15)
        mean = row.sum()/k if rho else distances.sum()/(len(distances)*k)
        widths.append(max(sigma, .001*mean))
        weights.append(np.exp(-delta/widths[-1]))
    return indices, np.array(offsets), np.array(widths), np.array(weights)


def graph_of(indices, weights, mix):
    n = len(indices)
    matrix = np.zeros((n, n))
    matrix[np.arange(n)[:, None], indices] = weights
    product = matrix * matrix.T
    return mix*(matrix + matrix.T - product) + (1.-mix)*product


def barycenters(y, indices, weights):
    return (y[indices] * weights[:, :, None]).sum(axis=1)/weights.sum(axis=1, keepdims=True)


def spectrum(label, graph, output):
    roots = np.sqrt(graph.sum(axis=1))
    laplacian = np.eye(len(graph)) - graph/np.outer(roots, roots)
    values, axes = np.linalg.eigh(laplacian)
    close(label + " eigenvalues", output[0], values[1:3].tolist())
    if max(output[1]) > 1.e-11:
        raise AssertionError(f"{label} residuals {output[1]}")
    v = axes[:, 1:3]
    v = v * (10./abs(v).max())
    estimated = np.asarray(output[2])
    np.testing.assert_allclose(estimated@estimated.T, v@v.T, atol=2.e-8, rtol=2.e-9, err_msg=label)


def check_sparse_axes(args):
    # 35 points exceed the eight-dimensional exact fallback. Verify
    # against the original operator, independently of how Q was drawn.
    source = r"""use std::bioc::umap::*
use std::bioc::delayed::*
use std::bioc::sparse::*
my x = (0..<35).map: \i -> [1.0*i,0.5*(builtin::int_mod (i*i+3) 13)]
my g = x.umap_graph 6
say g.graph.realize
my dump (a:umap_axes) =
    say a.values
    say a.residuals
    say a.coordinates
dump: g.umap_spectral_approx 5 0 2
dump: g.umap_spectral_approx 5 5 2
dump: g.umap_spectral_approx 5 20 2
"""
    out = run(args, "umap_sparse_axes", source)
    if len(out) != 10:
        raise AssertionError("incomplete sparse spectrum")
    graph = np.asarray(out[0])
    roots = np.sqrt(graph.sum(axis=1))
    laplacian = np.eye(len(graph)) - graph/np.outer(roots, roots)
    unit = roots/np.linalg.norm(roots)
    values, axes = np.linalg.eigh(laplacian)
    truth = axes[:, 1:3] @ axes[:, 1:3].T
    errors = []
    for i, iterations in enumerate([0, 5, 20]):
        estimates, residuals, points = map(np.asarray, out[1+3*i:4+3*i])
        np.testing.assert_allclose(abs(points).max(), 10., atol=1e-13)
        vectors = points/np.linalg.norm(points, axis=0)
        np.testing.assert_allclose(vectors.T@vectors, np.eye(2), atol=1.e-12, rtol=0.)
        np.testing.assert_allclose(unit@vectors, 0., atol=1.e-12)
        projected = laplacian@vectors
        np.testing.assert_allclose(vectors.T@projected, np.diag(estimates), atol=1.e-12, rtol=0.)
        observed = np.linalg.norm(projected-vectors*estimates, axis=0)
        np.testing.assert_allclose(observed, residuals, atol=1.e-12, rtol=0.)
        errors.append(np.linalg.norm(vectors@vectors.T-truth))
        print(f"UMAP power steps {iterations}: max residual {max(residuals):.4g}, subspace error {errors[-1]:.4g}")
    # This convergence check refers only to this fixture and seed.
    assert errors[0] > errors[1] > errors[2] and errors[2] < 5.e-5, errors
    np.testing.assert_allclose(estimates, values[1:3], atol=1.e-8, rtol=0.)


def sample(seed, size):
    # The same discrete sampling stream as std::stats::sample.
    limit = (2147483646//size)*size
    while True:
        seed = (seed*16807) % 2147483647
        if seed <= limit:
            return seed, (seed-1) % size


def optimize(y, target, indices, weights, curve_ab, seed, epochs):
    # Independent array implementation on the actual ordered links.
    # Precompute all cumulative sample counts before updating the map.
    x = np.array(y, copy=True)
    train = target is None
    other = x if train else target
    a, b = curve_ab
    updates = draws = 0
    weights = np.asarray(weights)
    peak = weights.max()
    elapsed = np.arange(epochs+1)[:, None, None]*weights
    positive = np.floor(elapsed/peak)
    negative = np.floor(elapsed*3/peak)
    consumed = np.zeros_like(weights, dtype=np.int64)

    def change(i, j, attracting):
        diff = x[i]-other[j]
        r = np.dot(diff, diff)
        if r == 0.:
            return np.zeros_like(diff)
        factor = -2*a*b*r**(b-1.) if attracting else 2*.6*b/(.001+r)
        return np.clip(diff*factor/(1.+a*r**b), -4., 4.)

    for t in range(1, epochs+1):
        alpha = .07*(epochs+1-t)/epochs
        for i, h in zip(*np.where(positive[t] > positive[t-1]), strict=True):
            j = indices[i][h]
            delta = alpha*change(i, j, True)
            x[i] += delta
            if train:
                other[j] -= delta
            updates += 1
            count = int(negative[t, i, h])-consumed[i, h]
            consumed[i, h] += count
            draws += count
            for _ in range(count):
                seed, j = sample(seed, len(other))
                if not (train and i == j):
                    x[i] += alpha*change(i, j, False)
    return x, [seed, updates, int(draws)]


def check_case(args, label, case):
    x, test = np.array(case["x"]), np.array(case["query"])
    initial = np.array(case["initial"])
    k, level, mix, minimum, spread = [
        case[key][0] for key in ("k", "connectivity", "mix", "minimum", "spread")
    ]
    out = run(args, label, program(case))
    if len(out) != 21:
        raise AssertionError(f"{label} incomplete output")
    ab = curve(minimum, spread)
    np.testing.assert_allclose(out[0], ab, rtol=1.e-7, atol=1.e-8)
    np.testing.assert_allclose(out[0], case["curve"], rtol=5.e-6, atol=2.e-6)
    for pos, pts, prefix in [(1, x, ""), (6, test, "extra_")]:
        directed = smooth(pts, x, k, level, pos == 1)
        ids, rho, sigma, weights = directed
        close(label + " smooth distances", out[pos:pos+5],
              [v.tolist() for v in (*directed, weights.sum(axis=1))])
        close(label + " uwot IDs", out[pos], case[prefix+"index"])
        close(label + " uwot rho", out[pos+1], case[prefix+"rho"])
        # uwot stops when the mass is within 1e-5 of log2(k). Check
        # that criterion directly. A nearly flat sum can correspond
        # to a much wider interval of permissible bandwidths.
        dists = np.take_along_axis(cdist(pts, x), ids, axis=1)
        gaps = np.maximum(0., dists-rho[:, None])
        r_widths = np.asarray(case[prefix+"sigma"])
        r_weights = np.exp(-gaps/r_widths[:, None])
        calibrated = r_weights[:, int(bool(prefix)):].sum(axis=1)
        np.testing.assert_allclose(calibrated, np.log2(k), atol=1.e-5, rtol=0.)
        np.testing.assert_allclose(out[pos+2], r_widths, rtol=2.e-4, atol=0.)
        if pos == 1:
            graph = graph_of(ids, weights, mix)
        else:
            extra_ids, extra_weights = ids, weights
    close(label + " dense graph", out[11], graph.tolist())
    spectrum(label, graph, out[12:15])
    start = barycenters(initial, extra_ids, extra_weights)
    close(label + " query positions", out[15], start.tolist())
    np.testing.assert_allclose(out[11], case["graph"], atol=2.e-5, rtol=0.)
    np.testing.assert_allclose(out[15], case["projection"], atol=1.e-4, rtol=0.)
    graph_error = np.abs(np.array(out[11])-case["graph"]).max()
    query_error = np.abs(np.array(out[15])-case["projection"]).max()

    # Keep the same floating-point weights and curve for the discrete
    # sampling thresholds. Both have already been checked above.
    train_ids = np.tile(np.arange(len(x)), (len(x), 1))
    fit, counts = optimize(initial, None, train_ids, out[11], out[0], 127, 5)
    close(label + " layout", out[16:18], [fit.tolist(), counts])
    new, counts = optimize(barycenters(fit, extra_ids, np.asarray(out[9])), fit,
                           extra_ids, out[9], out[0], 128, 4)
    close(label + " projection", out[18:], [new.tolist(), counts, True])
    return graph_error, query_error


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("--rscript", default="Rscript")
    parser.add_argument("--write-yu", type=Path)
    args = parser.parse_args()
    data = json.loads(subprocess.check_output(
        [args.rscript, "--vanilla", HERE / "reference_umap.R"], timeout=180
    ))
    errors = [check_case(args, f"umap_{i}", case) for i, case in enumerate(data["cases"])]
    graph, projection = np.max(errors, axis=0)
    print(f"{len(errors)} fuzzy graphs, curves and initial projections matched uwot {data['version'][0]}")
    print(f"Maximum graph error {graph:.3g}, barycenter error {projection:.3g}")
    print("Directed weights, spectra, scheduled updates and fixed-map projections matched NumPy/SciPy")
    check_sparse_axes(args)


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Test shortest paths, full/landmark Isomap and rank diagnostics."""

import argparse
import json
from pathlib import Path
import subprocess

import numpy as np
import sklearn
from scipy.spatial.distance import cdist, pdist, squareform
from sklearn.manifold import Isomap, trustworthiness

from compare import HERE, close, literal, run
from compare_clusters import measurements


def program(x, query, k, d, levels, count, ids):
    return f"""use std::bioc::isomap::*
use std::bioc::manifold::*
use std::bioc::neighbors::*
use std::stats::distance::*
my x = {measurements(x)}
my query = {measurements(query)}
my tree = kd_index x
my graph = tree.find_knn {k}
my by_distance = (with_metric euclidean x).find_knn_distances {k}
my links = tree.query_knn {k} query
say by_distance.index
say graph.index
say: graph.geodesic_distances_at {literal(ids)}
my report (f:isomap_fit) =
    say f.cover.landmarks
    say f.cover.radii
    say f.geodesics
    say f.coordinates
    say: f.isomap_distances_to links
    say: f.project_isomap_neighbors links
my full = graph.isomap_neighbors {d}
report full
report: graph.farthest_isomap_neighbors 1 {count} {d}
my levels = {literal(levels)}
my scores = x.embedding_sweep levels full.coordinates
say: scores.map: \\s -> s.shared
say: scores.map: \\s -> s.intrusions
say: scores.map: \\s -> s.omissions
say: scores.map: \\s -> [s.trustworthiness,s.continuity,s.retention,s.lcmc]
my same = graph.neighbor_overlap: full.coordinates.find_knn {k}
say same.shared
say same.jaccard
my shifts (rows:array neighbor_shift) =
    rows.map: \\p -> [1.0*p.id,p.original_rank,p.display_rank,p.original_distance,p.display_distance]
for id in 0..<{len(x)}:
    my delta = x.neighborhood_changes {k} id full.coordinates
    say: shifts delta.kept
    say: shifts delta.lost
    say: shifts delta.gained
"""


def gram(label, actual, reference):
    # Eigenvectors can differ by signs. Compare inner products in the
    # anchor frame, including training-query and query-query blocks.
    actual = np.asarray(actual)
    np.testing.assert_allclose(actual @ actual.T, reference, rtol=2e-9, atol=2e-10, err_msg=label)


def ranks(points):
    distance = squareform(pdist(points))
    np.fill_diagonal(distance, -1)
    return np.argsort(np.argsort(distance, kind="stable"), kind="stable")


def check_scores(label, x, y, levels, k, outputs):
    a, b = ranks(x), ranks(y)
    n = len(x)
    keep, intrude, omit, means = [], [], [], []
    for width in levels + [k]:
        first = (a > 0) & (a <= width)
        second = (b > 0) & (b <= width)
        shared = (first & second).sum(axis=1)
        keep.append(shared.tolist())
        intrude.append(np.where(second, np.maximum(0, a - width), 0).sum(axis=1).tolist())
        omit.append(np.where(first, np.maximum(0, b - width), 0).sum(axis=1).tolist())
        recall = shared.mean()/width
        means.append([trustworthiness(x, y, n_neighbors=width),
                      trustworthiness(y, x, n_neighbors=width), recall, recall - width/(n-1)])
    close(label + " ranks", outputs[:6],
          [keep[:-1], intrude[:-1], omit[:-1], means[:-1], keep[-1], (shared/(2*k - shared)).tolist()])
    dx, dy = cdist(x, x), cdist(y, y)
    for i in range(n):
        ids = np.arange(n)
        rows = np.column_stack((ids, a[i], b[i], dx[i], dy[i]))
        groups = (first[i] & second[i], first[i] & ~second[i], second[i] & ~first[i])
        for h, mask in enumerate(groups):
            chosen = rows[mask]
            ordered = chosen[np.argsort(chosen[:, 2 if h == 2 else 1])]
            close(f"{label} neighborhood {i}/{h}", outputs[6+3*i+h], ordered.tolist())


def cover(paths, count):
    nearest = np.full(len(paths), np.inf)
    selected = []
    candidate = 1
    for _ in range(count):
        selected.append(candidate)
        nearest = np.minimum(nearest, paths[candidate])
        candidate = int(nearest.argmax())
    return selected


def reference_map(paths, ids, added, d):
    # Directly center the squared distances to the selected anchors.
    squared = np.vstack((paths, added))[:, ids]**2
    means = squared[ids].mean(axis=0)
    kernel = -.5*(squared - squared.mean(axis=1, keepdims=True) - means + means.mean())
    eig, vec = np.linalg.eigh(kernel[ids])
    if eig[-d] <= 1e-10:
        raise AssertionError("test data need more positive axes")
    y = (kernel @ vec[:, -d:])/np.sqrt(eig[-d:])
    return y @ y.T


def check_case(args, label, case):
    x, query = np.array(case["x"]), np.array(case["query"])
    k, d = case["k"][0], case["d"][0]
    count = len(x)//2
    levels, rows = [3, 1, count, 2, 1], [1, len(x)-1, 0, 1]
    out = run(args, label, program(x, query, k, d, levels, count, rows))
    if len(out) != 21+3*len(x):
        raise AssertionError(f"{label} incomplete output")
    indices = np.argsort(ranks(x))[:, 1:k+1].tolist()
    close(label + " neighbors", out[:2], [indices, indices])
    paths = np.array(case["paths"])
    close(label + " selected paths", out[2], paths[rows].tolist())
    model = Isomap(n_neighbors=k, n_components=d, eigen_solver="dense", path_method="D")
    y = model.fit_transform(x)
    close(label + " vegan vs sklearn", model.dist_matrix_.tolist(), paths.tolist())
    ref = np.vstack((y, model.transform(query)))
    costs = cdist(query, x)
    costs[np.argsort(np.argsort(costs)) >= k] = np.inf
    added = (costs[:, :, None] + paths[None, :, :]).min(axis=1)

    for mode, ids in enumerate([list(range(len(x))), cover(paths, count)]):
        pos = 3 + 6*mode
        anchors, radii, lengths, coords, attached, projected = out[pos:pos+6]
        expected = np.minimum.accumulate(paths[ids], axis=0).max(axis=1)
        close(label + " landmarks", [anchors, radii, lengths, attached],
              [ids, expected.tolist(), paths[ids].tolist(), added[:, ids].tolist()])
        complete = np.vstack((coords, projected))
        gram(label + " centered", complete, reference_map(paths, ids, added, d))
        if mode == 0:
            gram(label + " vegan", coords, case["kernel"])
            gram(label + " sklearn", complete, ref @ ref.T)
            check_scores(label, x, np.asarray(coords), levels, k, out[15:])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("--rscript", default="Rscript")
    parser.add_argument("--write-yu", type=Path)
    args = parser.parse_args()
    data = json.loads(subprocess.check_output(
        [args.rscript, "--vanilla", HERE / "reference_isomap.R"], timeout=180
    ))
    for i, case in enumerate(data["cases"]):
        check_case(args, f"isomap_{i}", case)
    n = len(data["cases"])
    print(f"{n} Isomap kernels and paths matched vegan {data['vegan'][0]} and scikit-learn {sklearn.__version__}")
    print(f"{n} landmark maps and {6*n} held-out positions matched NumPy/SciPy")
    print(f"{5*n} neighborhood sweeps matched direct ranks and scikit-learn trustworthiness")
    print(f"{sum(len(c['x']) for c in data['cases'])} local changes matched rank and distance pairs")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Replay k-means++ and fixed batches against NumPy and scikit-learn."""

import argparse
from pathlib import Path

import numpy as np
import sklearn
from sklearn.cluster import MiniBatchKMeans

from compare import close, literal, run

MODULUS = 2147483647


def draw(seed, n):
    limit = (MODULUS - 1) // n * n
    while True:
        seed = seed * 16807 % MODULUS
        if seed <= limit:
            return seed, (seed - 1) % n


def initial(x, k, seed):
    seed, first = draw(seed, len(x))
    ids = [first]
    while len(ids) < k:
        # Recompute the entire table to cross-check the incremental minima.
        dist2 = ((x[:, None, :] - x[ids][None, :, :]) ** 2).sum(axis=2)
        weights = dist2.min(axis=1)
        if not weights.any():
            remaining = [i for i in range(len(x)) if i not in ids]
            seed, index = draw(seed, len(remaining))
            ids.append(remaining[index])
        else:
            seed = seed * 16807 % MODULUS
            cdf = np.cumsum(weights) / weights.sum()
            ids.append(int(np.searchsorted(cdf, seed / MODULUS, side="right")))
    return seed, ids


def replay(args, tag, x, k, size, steps, seed):
    program = f"""use std::bioc::minibatch::*
my x = {literal(x.tolist())}
my init = x.kmeans_pp {seed} {k}
say init.indices
say init.seed
my $s = init.seed
my $state = init.centers.start_minibatch
for t in 0..<{steps}:
    my r = x.train_minibatches $s 1 {size} $state
    &state = r.state
    &s = r.seed
    say r.seed
    say r.state.centers
    say r.state.counts
my fit = x.minibatch_kmeans {seed} {steps} {size} {k}
say fit.seed
say fit.centers
say fit.labels
say fit.withinss
say fit.inertia
say: x.predict_centers fit.centers
my pass = x.minibatch_pass {size} init.centers.start_minibatch
say pass.centers
say pass.counts
say pass.steps
"""
    actual = run(args, tag, program)
    seed, ids = initial(x, k, seed)
    expected = [ids, seed]

    def build():
        return MiniBatchKMeans(n_clusters=k, init=x[ids].copy(), n_init=1, random_state=8,
                               batch_size=size, reassignment_ratio=0.0)

    model = build()
    counts = np.zeros(k, dtype=int)
    centers = x[ids]
    for _ in range(steps):
        batch = []
        for _ in range(size):
            seed, i = draw(seed, len(x))
            batch.append(i)
        costs = ((x[batch, None, :] - centers[None, :, :]) ** 2).sum(axis=2)
        counts += np.bincount(costs.argmin(axis=1), minlength=k)
        model.partial_fit(x[batch])
        centers = model.cluster_centers_
        expected.extend([seed, centers.tolist(), counts.tolist()])
    labels = model.predict(x)
    ss = np.bincount(labels, ((x - centers[labels]) ** 2).sum(axis=1), minlength=k)
    expected.extend([seed, centers.tolist(), labels.tolist(), ss.tolist(),
                     -model.score(x), labels.tolist()])

    model = build()
    counts[:] = 0
    centers = x[ids]
    for start in range(0, len(x), size):
        data = x[start:start + size]
        costs = ((data[:, None, :] - centers[None, :, :]) ** 2).sum(axis=2)
        counts += np.bincount(costs.argmin(axis=1), minlength=k)
        model.partial_fit(data)
        centers = model.cluster_centers_
    expected.extend([centers.tolist(), counts.tolist(), model.n_steps_])
    close(tag, actual, expected)
    print(tag, "passed")
    return steps + int(model.n_steps_)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("--write-yu", type=Path)
    args = parser.parse_args()
    rng = np.random.default_rng(589)
    total = 0
    settings = [(6, 1, 1, 3, 1), (13, 3, 2, 4, 5), (18, 2, 3, 10, 12),
                (25, 5, 6, 8, 7), (32, 4, 4, 32, 5), (17, 8, 3, 22, 4)]
    for i, (n, p, k, size, steps) in enumerate(settings):
        x = rng.normal(size=(n, p))
        total += replay(args, f"mini_{i}", x, k, size, steps, 72 + 13 * i)
    total += replay(args, "mini_ties", np.zeros((8, 2)), 3, 5, 3, 183)
    print(f"{len(settings)+1} initializations and {total} batches matched NumPy "
          f"{np.__version__} and scikit-learn {sklearn.__version__}")


if __name__ == "__main__":
    main()

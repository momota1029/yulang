#!/usr/bin/env python3
"""Replay synthetic subspace iterations using NumPy QR and LAPACK SVD."""

import argparse
from dataclasses import dataclass
import math
from pathlib import Path

import numpy as np

from compare import literal, run


@dataclass
class Case:
    name: str
    x: np.ndarray
    k: int = 2
    extra: int = 1
    iterations: int = 1
    seed: int = 42
    center: bool = True
    scale: bool = False
    sparse: bool = True
    exact: bool = False


def cases():
    rng = np.random.default_rng(187)
    x = rng.normal(size=(23, 9))
    x[np.abs(x) < 0.94] = 0
    yield Case("tall", x, extra=2)
    yield Case("wide", x.T, iterations=2, center=False)
    yield Case("raw", x, iterations=0, extra=0, seed=2147483646, center=False)
    yield Case("scaled", x, scale=True, k=3, extra=2, seed=789)
    yield Case("rms", x, scale=True, center=False, seed=77)
    yield Case("delayed", x, sparse=False, iterations=0, seed=19)
    yield Case("delayed_wide", x.T, sparse=False, seed=715)
    yield Case("clipped", x, extra=20, exact=True)
    gaps = np.zeros((37, 8))
    gaps[[2, 9, 10, 31, 34, 35], [4, 2, 1, 5, 6, 7]] = [6, 2, -1, 3, -7, -5]
    yield Case("empty_rows", gaps)
    yield Case("empty_raw", gaps, center=False, extra=0)
    yield Case("empty_delayed", gaps, sparse=False)
    yield Case("small_support", gaps, extra=5, exact=True)
    # The sampled space already contains the whole image. Null vectors
    # are not unique, so compare predictions against the returned basis.
    low = rng.normal(size=(14, 2)) @ rng.normal(size=(2, 7))
    yield Case("two_directions", low, k=3, exact=True)
    yield Case("tied", np.diag([4., 4., 2., 0., 0., 0.]), extra=2,
               center=False, exact=True)
    yield Case("rank_one", np.outer(np.arange(1., 10.), np.arange(1., 8.)),
               k=4, exact=True)


def omega(n, width, seed):
    # Same simulation stream as std::stats::sample. Draw columns in
    # order. NumPy handles all subsequent linear algebra independently.
    def normal():
        nonlocal seed
        while True:
            seed = 16807 * seed % 2147483647
            x = 2 * seed / 2147483647 - 1
            seed = 16807 * seed % 2147483647
            y = 2 * seed / 2147483647 - 1
            r = x*x + y*y
            if 0 < r < 1:
                return x * math.sqrt(-2 * math.log(r) / r)
    return np.array([[normal() for _ in range(n)] for _ in range(width)]).T


def reference(c, z):
    a = z
    if c.exact:
        _, d, vt = np.linalg.svd(a, full_matrices=False)
        return d[:c.k], vt[:c.k].T
    if c.sparse and len(a) > np.count_nonzero(c.x):
        keep = np.any(c.x != 0, axis=1)
        a = z[keep]
        if c.center:
            a = np.vstack([a, np.sqrt((~keep).sum()) * z[~keep][0]])
    q = np.linalg.qr(a.T @ omega(len(a), c.k+c.extra, c.seed))[0]
    for _ in range(c.iterations):
        left = np.linalg.qr(a @ q)[0]
        q = np.linalg.qr(a.T @ left)[0]
    _, d, vt = np.linalg.svd(a @ q, full_matrices=False)
    return d[:c.k], q @ vt[:c.k].T


def program(c, unseen):
    options = (f"center={literal(c.center)},scale={literal(c.scale)},oversample={c.extra},"
               f"iterations={c.iterations},seed={c.seed},{c.k},m")
    source = "sparsify" if c.sparse else "delayed_rows"
    return f"""use std::bioc::delayed::*
use std::bioc::sparse::*
use std::bioc::singular::*
use std::bioc::randomized::*
my m = {source} {literal(c.x.tolist())}
my s = run_random_svd({options})
say s.u
say s.d
say s.v
say s.reconstruct
say: random_singular_values({options})
my p = run_random_pca({options})
say p.x
say p.rotation
say p.sdev
say p.variance
say: p.predict_rows m
say: p.predict_rows ({source} {literal(unseen.tolist())})
"""


def check(args, c):
    x = c.x
    n, p = x.shape
    center = x.mean(axis=0) if c.center else np.zeros(p)
    scale = np.linalg.norm(x-center, axis=0) / np.sqrt(n-1) if c.scale else np.ones(p)
    z = (x-center)/scale
    unseen = np.arange(3*p, dtype=float).reshape(3, p)/7 - 0.5
    unseen[1, :] = 0
    unseen[:, ::3] = 0
    expected, axes = reference(c, z)
    raw = run(args, "randomized_" + c.name, program(c, unseen))
    u, d, v, back, values, scores, rot, sdev, pct, train, test = map(np.asarray, raw)

    def same(label, a, b):
        np.testing.assert_allclose(a, b, rtol=2e-9, atol=2e-10, equal_nan=False,
                                   err_msg=f"{c.name} {label}")

    same("spectrum", d, expected)
    same("values only", values, d)
    same("orthonormal U", u.T @ u, np.eye(c.k))
    same("orthonormal V", v.T @ v, np.eye(c.k))
    same("orthonormal rotation", rot.T @ rot, np.eye(c.k))
    same("reconstruction", back, (u*d) @ v.T)
    same("projected approximation", back, (z @ axes) @ axes.T)
    same("U D = Z V", u*d, z @ v)
    same("fitted scores", scores, z @ rot)
    same("fitted projection", train, scores)
    same("held-out projection", test, ((unseen-center)/scale) @ rot)
    same("sdev", sdev, expected/np.sqrt(n-1))
    same("total variance denominator", pct, 100*expected**2/np.sum(z*z))
    same("energy identity", np.sum(z*z), np.sum(d*d) + np.sum((z-back)**2))
    optimum = np.linalg.svd(z, compute_uv=False)
    if np.any(d > optimum[:c.k] + 2e-9*optimum[0]):
        raise AssertionError(f"{c.name} singular value exceeds full decomposition")
    ratio = np.linalg.norm(z - back) / np.linalg.norm(z)
    best = np.linalg.norm(optimum[c.k:]) / np.linalg.norm(z)
    print(f"{c.name}: relative residual {ratio:.8g}, optimal {best:.8g}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("--write-yu", type=Path, help="save programs for Wasm replay")
    args = parser.parse_args()
    print("NumPy", np.__version__)
    for c in cases():
        check(args, c)


if __name__ == "__main__":
    main()

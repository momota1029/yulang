#!/usr/bin/env python3
"""Check signed spectra, reconstruction, matrix functions and singular solves."""

import argparse
import json
from pathlib import Path
import subprocess

import numpy as np

from compare import HERE, literal, run
from compare_clusters import measurements


def check(args, i, case, factor=1.0):
    base = np.array(case["x"], dtype=float)
    n = len(base)
    rhs = np.arange(n, dtype=float) - 0.25
    program = f"""use std::stats::spectral::*
my x = {measurements(base)}
my s = {factor}
my scaled = x.map: \\row -> row.map: \\v -> v*s
my b = {literal(rhs.tolist())}
my fit = symmetric_eigen scaled
say fit.values
say: symmetric_eigenvalues scaled
say fit.axes
say fit.reconstruct_symmetric
my absolute(v:float) = if v < 0.0: -v else: v
say: fit.eigen_transform absolute
say: fit.eigen_rank 1.0e-11
say: fit.eigen_solve 1.0e-11 (b.map: \\v -> v*s)
say fit.sweeps
"""
    # Explicit decimal point in scientific literals for the Yulang lexer.
    program = program.replace("1e+180", "1.0e180").replace("1e-180", "1.0e-180")
    tag = f"spectral_{i:02d}"
    values, direct, axes, result, absolute, rank, solution, sweeps = run(args, tag, program)
    if not 0 <= sweeps < 100 or direct != values:
        raise AssertionError(f"{tag}: spectrum changed when omitting the eigenvectors")
    actual = np.array(values)/factor
    v = np.array(axes)
    ref, vectors = np.linalg.eigh(base)
    threshold = max(abs(ref)) * 1e-11
    if rank != sum(abs(ref) > threshold):
        raise AssertionError(f"{tag}: incorrect numerical rank")
    mask = abs(ref) > threshold
    expected = vectors[:, mask] @ ((vectors[:, mask].T @ rhs)/ref[mask])
    abs_matrix = (vectors * abs(ref)) @ vectors.T
    checks = [
        (actual, case["values"]), (actual, ref[::-1]), (v @ v.T, np.eye(n)),
        (base @ v.T, v.T*actual), (np.array(result)/factor, base),
        (np.array(absolute)/factor, abs_matrix), (solution, expected),
    ]
    for j, (x,y) in enumerate(checks):
        np.testing.assert_allclose(x,y,rtol=2e-10,atol=2e-11,err_msg=f"{tag}:{j}")
    if not np.array_equal(result, np.transpose(result)):
        raise AssertionError(f"{tag}: asymmetric reconstruction")
    for row in v:
        if row[np.argmax(abs(row))] < 0:
            raise AssertionError(f"{tag}: eigenvector sign")
    return np.max(abs(v @ v.T - np.eye(n))), np.max(abs(base @ v.T - v.T*actual))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("--rscript", default="Rscript")
    parser.add_argument("--write-yu", type=Path)
    args = parser.parse_args()
    data = json.loads(subprocess.check_output(
        [args.rscript, "--vanilla", HERE / "reference_spectral.R"], timeout=180
    ))
    residuals = [check(args, i, case) for i,case in enumerate(data)]
    for i, factor in enumerate((1e-180, 1e180), len(data)):
        residuals.append(check(args, i, data[8], factor))
    orth, residual = np.max(residuals, axis=0)
    print(f"{len(residuals)} symmetric decompositions matched R eigen and NumPy eigh")
    print(f"max orthogonality error {orth:.4g}, max scaled eigenpair residual {residual:.4g}")


if __name__ == "__main__":
    main()

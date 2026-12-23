#!/usr/bin/env python3
"""Compare block reductions and reusable transforms with Bioconductor on synthetic data."""

import argparse
import json
import math
from pathlib import Path
import subprocess

from compare import HERE, close, contributions, literal, run, transpose


def orthogonal(label, matrix):
    columns = transpose(matrix)
    for i, a in enumerate(columns):
        for j, b in enumerate(columns):
            close(f"{label}[{i},{j}]", math.fsum(x*y for x, y in zip(a, b, strict=True)),
                  float(i == j))


def groups(d):
    # Compare whole eigenspaces, allowing signs and rotations of tied vectors.
    # The examples do not truncate a group in the middle.
    start = 0
    while start < len(d) and d[start] > 1e-12*d[0]:
        end = start + 1
        while end < len(d) and math.isclose(d[end], d[start], rel_tol=1e-12):
            end += 1
        yield range(start, end)
        start = end


def check_subspace(name, vectors, basis, ref_vectors, ref_basis, group):
    close(f"{name} {group}", contributions(vectors, basis, group),
          contributions(ref_vectors, ref_basis, group))


def program(case, size):
    flags = ", ".join(f"{key}={literal(case[key][0])}" for key in ("center", "scale"))
    options = f"{flags}, rank=just {case['k'][0]}, block_size={size}"
    src = f"""use std::bioc::delayed::*
use std::bioc::sparse::*
use std::bioc::scaled::*
use std::bioc::singular::*
use std::bioc::products::*
my m = sparsify {literal(case['input'])}
my z = scaled_matrix({flags}, m)
say z.realize
my op = m.column_products (fit_column_scale({flags}, m))
say: op.matvec {literal(case['right'])}
say: op.crossprod {literal(case['left'])}
my s = run_svd({options}, m)
say s.d
say s.u
say s.v
say s.reconstruct
say: singular_values({options}, m)
"""
    if "pca" in case:
        src += f"""my p = run_pca({options}, m)
say p.rotation
say p.x
say p.sdev
say p.variance
say p.transform.centers
say p.transform.scales
say: p.predict_rows m
say: p.predict_rows (delayed_rows {literal(case['pca']['holdout'])})
say: (p.transform.restore_columns z).realize
say: p.predict_rows (sparsify {literal(case['pca']['unseen'])})
"""
    return src


def check_case(args, i, case, size):
    name = f"decomposition_{i:02}_{size}"
    z, zv, ztw, d, u, v, back, values, *pca = run(args, name, program(case, size))
    close(name + " Z v", zv, case["zv"])
    close(name + " t(Z) w", ztw, case["ztw"])
    close(name + " transformed", z, case["transformed"])
    close(name + " singular values", d, case["d"])
    close(name + " values only", values, case["d"])
    orthogonal(name + " U", u)
    orthogonal(name + " V", v)
    for g in groups(case["d"]):
        check_subspace(name + " U", u, u, case["u"], case["u"], g)
        check_subspace(name + " V", v, v, case["v"], case["v"], g)
        check_subspace(name + " UV", u, v, case["u"], case["v"], g)
    scaled = [[a*b for a, b in zip(row, case["d"], strict=True)] for row in case["u"]]
    close(name + " reconstruction", back, contributions(scaled, case["v"], range(len(d))))
    if len(d) == min(len(u), len(v)):
        close(name + " full reconstruction", back, z)
    if "pca" not in case:
        assert not pca
        return

    ref = case["pca"]
    rotation, scores, sdev, variance, center, scale, fitted, prediction, restored, sparse_pred = pca
    for key, actual in [("sdev", sdev), ("variance", variance), ("origin", center), ("divisor", scale)]:
        close(name + " " + key, actual, ref[key])
    close(name + " train", fitted, scores)
    close(name + " restore", restored, case["input"])
    orthogonal(name + " rotation", rotation)
    # Even a null direction must be applied consistently to new observations.
    holdout = [[(x-a)/b for x,a,b in zip(row, center, scale, strict=True)] for row in ref["holdout"]]
    close(name + " prediction", prediction, contributions(holdout, transpose(rotation), range(len(v))))
    unseen = [[(x-a)/b for x,a,b in zip(row, center, scale, strict=True)] for row in ref["unseen"]]
    close(name + " sparse prediction", sparse_pred, contributions(unseen, transpose(rotation), range(len(v))))
    for g in groups(ref["sdev"]):
        check_subspace(name + " sparse holdout", sparse_pred, rotation, ref["sparse_pred"], ref["rotation"], g)
        check_subspace(name + " rotation", rotation, rotation, ref["rotation"], ref["rotation"], g)
        check_subspace(name + " scores", scores, rotation, ref["scores"], ref["rotation"], g)
        check_subspace(name + " holdout", prediction, rotation, ref["projected"], ref["rotation"], g)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("--rscript", default="Rscript")
    parser.add_argument("--write-yu", type=Path, help="save programs for Wasm replay")
    args = parser.parse_args()
    refs = json.loads(subprocess.check_output(
        [args.rscript, "--vanilla", HERE / "reference_sources.R"], timeout=120))
    print(", ".join(f"{k} {v[0]}" for k, v in refs["versions"].items()))
    count = pca = 0
    for i, case in enumerate(refs["cases"]):
        for size in ((1, 3, 64) if i < 3 else (3,)):
            check_case(args, i, case, size)
            count += 1
            pca += int("pca" in case)
    print(f"{count} SVDs with and without vectors, {pca} PCAs with held-out predictions matched")


if __name__ == "__main__":
    main()

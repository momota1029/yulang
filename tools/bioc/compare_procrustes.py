#!/usr/bin/env python3
"""Check aligned maps, projections, anchored fits and rearrangements of rows."""

import argparse
import json
from pathlib import Path
import subprocess

import numpy as np
import scipy
from scipy.linalg import orthogonal_procrustes
from scipy.spatial import procrustes

from compare import HERE, close, literal, run
from compare_clusters import measurements


def program(case, weights, anchors):
    return f"""use std::bioc::procrustes::*
my x = {measurements(case["x"])}
my ref = {measurements(case["target"])}
my extra = {measurements(case["extra"])}
my orders = {literal(case["orders"])}
my weights = {literal(weights)}
my anchors = {literal(anchors)}
my fit = x.procrustes ref
say fit.scale
say fit.rotation
say fit.coordinates
say fit.residuals
say fit.rmse
say: fit.apply_procrustes extra
say: (x.rigid_procrustes ref).coordinates
say [fit.correlation,fit.disparity,x.procrustes_correlation ref,ref.procrustes_correlation x]
my p = x.procrustes_permutations orders ref
say p.correlation
say p.permutations
say p.p_value
my report (f:procrustes_fit) =
    say f.coordinates
    say f.residuals
    say [f.scale,f.correlation,f.rmse]
report: x.weighted_procrustes weights ref
report: x.weighted_rigid_procrustes weights ref
report: x.procrustes_at anchors ref
"""


def weighted(x, target, w, rescale):
    weights = w / w.sum()
    a, b = weights @ x, weights @ target
    root = np.sqrt(weights)[:, None]
    left, right = root*(x-a), root*(target-b)
    transform, trace = orthogonal_procrustes(left, right)
    c = trace/(np.linalg.norm(left)*np.linalg.norm(right))
    scale = trace/np.square(left).sum() if rescale else 1.
    coordinates = scale*(x-a) @ transform+b
    residuals = np.linalg.norm(target-coordinates, axis=1)
    rmse = np.sqrt(weights @ (residuals**2))
    return [coordinates.tolist(), residuals.tolist(), [scale, c, rmse]]


def check_case(args, index, case):
    label = f"procrustes_{index}"
    x, y = np.array(case["x"]), np.array(case["target"])
    w = np.arange(len(x)) % 5
    flags = np.arange(len(x)) % 3 != 2
    data = program(case, w.astype(float).tolist(), np.nonzero(flags)[0].tolist())
    out = run(args, label, data)
    close(label + " vegan", out[:7], [case["scale"][0], case["rotation"], case["coordinates"],
          case["residuals"], case["rmse"][0], case["predicted"], case["rigid"]])
    _, _, disparity = procrustes(y, x)
    c = case["correlation"][0]
    close(label + " unit norm", out[7], [c, disparity, c, c])
    close(label + " protest", out[8:11], [c, case["permutations"], case["p"][0]])
    expected = weighted(x, y, w, True) + weighted(x, y, w, False) + weighted(x, y, flags, True)
    close(label + " weighted", out[11:], expected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("--rscript", default="Rscript")
    parser.add_argument("--write-yu", type=Path)
    args = parser.parse_args()
    data = json.loads(subprocess.check_output(
        [args.rscript, "--vanilla", HERE / "reference_procrustes.R"], timeout=180
    ))
    cases = data["cases"]
    for index, case in enumerate(cases):
        check_case(args, index, case)
    n = len(cases)
    orders = sum(len(case["orders"]) for case in cases)
    print(f"{2*n} rigid/scaled maps, {3*n} projections and {orders} permutations matched vegan {data['vegan'][0]}")
    print(f"{n} disparities and {3*n} weighted/anchored maps matched SciPy {scipy.__version__}")


if __name__ == "__main__":
    main()

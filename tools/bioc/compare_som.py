#!/usr/bin/env python3
"""Check lattice geometry, batch SOMs with kohonen and online updates in row order."""

import argparse
import json
import math
from pathlib import Path
import subprocess

from compare import HERE, close, literal, run
from compare_clusters import measurements


def grid_expression(grid):
    shape = "hexagonal" if grid["hex"][0] else "rectangular"
    base = f"{shape}_grid {grid['w'][0]} {grid['h'][0]}"
    return f"({base}).toroidal_grid" if grid["wrap"][0] else base


def geometry(args, grids):
    source = "use std::bioc::som::*\n"
    expected = []
    for i, g in enumerate(grids):
        source += f"my g{i} = {grid_expression(g)}\nsay g{i}.som_positions\nsay g{i}.som_distances\n"
        expected += [g["positions"], g["distances"]]
    close("lattice", run(args, "som_geometry", source), expected)
    print(len(grids), "position tables and grid distance matrices matched")


def batch(args, i, case):
    tag = f"som_{i:02}"
    kernel = "som_" + case["kernel"][0]
    source = f"""use std::bioc::som::*
my g = {grid_expression(case["grid"])}
my x = {measurements(case["x"])}
my initial = {measurements(case["init"])}
my radii = {literal([float(x) for x in case["radii"]])}
my future = {measurements(case["future"])}
my a = x.batch_som_by {kernel} g [radii[0]] initial
my b = x.batch_som_by {kernel} g [radii[1]] a.codes
my fit = x.batch_som_by {kernel} g radii initial
say a.codes
say b.codes
say fit.codes
say fit.labels
say fit.squared_distances
say fit.quantization_error
say: case fit.topographic_error:
    nil -> -1.0
    just e -> e
say fit.som_counts
say: fit.som_plane 1
say fit.som_u_matrix
my pred = future.project_som fit
say pred.labels
say pred.squared_distances
"""
    expected = [*case["history"], case["labels"], case["squared"], case["qe"][0], case["te"][0],
                case["hit"], case["plane"], case["umatrix"], case["projected"], case["predicted"]]
    close(tag, run(args, tag, source), expected)
    print(tag, case["kernel"][0], "codes, maps, labels, errors and held-out rows matched")


def online(args, cases):
    # The row order is part of this operation. Do not use R's random order.
    source = "use std::bioc::som::*\n"
    expected = []
    for i, case in enumerate(cases):
        g, x, initial = case["grid"], case["x"], case["init"]
        radii = [float(v) for v in case["radii"]]
        rates = [0.5, 0.33, 0.125]
        kernel = case["kernel"][0]
        codes = [row.copy() for row in initial]
        source += f"""my grid{i} = {grid_expression(g)}
my data{i} = {measurements(x)}
my init{i} = {measurements(initial)}
my fit{i} = data{i}.online_som_by som_{kernel} grid{i} {literal(radii)} {literal(rates)} init{i}
say fit{i}.codes
say fit{i}.labels
"""

        def winner(obs):
            return min(range(len(codes)), key=lambda c: math.dist(obs, codes[c]))

        for rate, radius in zip(rates, radii):
            for row in x:
                unit = winner(row)
                for j, proto in enumerate(codes):
                    d = g["distances"][j][unit]
                    if kernel == "bubble":
                        w = float(d <= radius)
                    else:
                        w = math.exp(-0.5 * (d/radius)**2)
                    codes[j] = [(1 - rate*w)*a + rate*w*b for a, b in zip(proto, row)]
        expected.extend([codes, [winner(row) for row in x]])
    close("online", run(args, "som_online", source), expected)
    print(len(cases), "online maps matched sequential Python updates")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("--rscript", default="Rscript")
    parser.add_argument("--write-yu", type=Path)
    args = parser.parse_args()
    data = json.loads(subprocess.check_output(
        [args.rscript, "--vanilla", HERE / "reference_som.R"], timeout=180
    ))
    cases = data["cases"]
    geometry(args, [case["grid"] for case in cases] + data["layouts"])
    for i, case in enumerate(cases):
        batch(args, i, case)
    print(len(cases), "batch maps matched kohonen", data["package"][0])
    online(args, cases)


if __name__ == "__main__":
    main()

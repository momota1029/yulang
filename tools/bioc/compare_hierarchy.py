#!/usr/bin/env python3
"""Check splits, merges and leaf summaries against cluster and bluster."""

import argparse
import json
from pathlib import Path
import subprocess

from compare import HERE, close, literal, run
from compare_clusters import measurements


def check(args, i, case):
    tag = f"hierarchy_{i:02}"
    program = f"""use std::stats::distance::*
use std::stats::cluster::*
use std::bioc::ensemble::*
use std::bioc::delayed::*
my x = {measurements(case["x"])}
my ks = {literal(case["k"])}
my cloud = with_metric manhattan x
my summary (t:cluster_tree) =
    say t.heights
    say t.leaf_heights
    say t.leaf_depths
    say: case t.hierarchy_coefficient:
        nil -> []
        just h -> [h]
    say t.cophenetic_distances
    say: ks.map: \\k -> t.cut k
my top = diana x
my city = diana_distances cloud
summary top
summary: hclust_average x
summary city
say top.leaf_order
say city.leaf_order
say: diana_groups ks[1] x
say: diana_distance_groups ks[1] cloud
my names n = (0..<n).map: \\i -> i.show
my ordered = x.cluster_matrix_by diana diana (names (builtin::length x)) (names (builtin::length x[0]))
say ordered.row_order
say ordered.col_order
say ordered.values.realize
"""
    result = run(args, tag, program)
    assert len(result) == 25
    for j, name in enumerate(("divisive", "average", "city")):
        ref = case[name]
        fields = ("height", "leaf", "depth", "coefficient", "distances", "cuts")
        for k, field in enumerate(fields):
            close(f"{tag} {name} {field}", result[6*j+k], ref[field])
    close(tag + " leaf orders", result[18:20], [case["divisive"]["order"], case["city"]["order"]])
    close(tag + " early cut", result[20:22], [case["divisive"]["cuts"][1], case["city"]["cuts"][1]])
    close(tag + " bluster", [result[20], result[11][1]], case["labels"])
    close(tag + " row/column orders", result[22:24], [case["divisive"]["order"], case["columns"]])
    close(tag + " ordered cells", result[24], case["reordered"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("--rscript", default="Rscript")
    parser.add_argument("--write-yu", type=Path)
    args = parser.parse_args()
    data = json.loads(subprocess.check_output(
        [args.rscript, "--vanilla", HERE / "reference_hierarchy.R"], timeout=180
    ))
    for i, case in enumerate(data["cases"]):
        check(args, i, case)
    n = len(data["cases"])
    pairs = sum(len(case["divisive"]["distances"]) for case in data["cases"])
    print(f"{3*n} trees, {3*pairs} pair heights and {12*n} cuts matched cluster {data['cluster'][0]}")
    print(f"{2*n} partitions matched bluster {data['bluster'][0]} DianaParam and AgnesParam")
    cells = sum(len(case["x"]) * len(case["columns"]) for case in data["cases"])
    print(f"{2*n} axis orders and {cells} cells matched diana(x) and diana(t(x))")


if __name__ == "__main__":
    main()

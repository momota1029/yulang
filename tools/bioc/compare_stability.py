#!/usr/bin/env python3
"""Check cluster stability on identical row draws in R and Yulang."""

import argparse
import json
from pathlib import Path
from statistics import mean, median
import subprocess

from compare import HERE, close, literal, run
from compare_clusters import defined, measurements


def codes(values):
    order = list(dict.fromkeys(values))
    return [order.index(x) for x in values]


def check(args, number, case):
    tag = f"stability_{number:02}"
    x = [[v] for v in case["x"]]
    indices = case["draws"]
    program = f"""use std::bioc::bluster::*
use std::bioc::communities::*
use std::bioc::delayed::*
use std::bioc::sparse::*
use std::bioc::stability::*
use std::stats::*
use std::stats::cluster::*
my x = {measurements(x)}
my a = {literal(case["labels"])}
my draws = {literal(indices)}
my fit rows = rows.map: \\row -> if row[0] < (-2.0): 0 else if row[0] < 2.0: 1 else: 2
my show_value(z: opt float) = case z:
    nil -> []
    just v -> [v]
my report (s:stability_summary) =
    say s.levels
    say s.sizes
    say s.counts
    say: s.ratio.map: \\row -> row.map show_value
    say s.scores
    say s.index
report: (sparsify x).resampled_stability draws a fit
my back = (delayed_rows x).delayed_transpose.delayed_transpose
report: back.resampled_stability_by unadjusted_pairwise_rand mean draws a fit
my ward k rows = (hclust_ward rows).cut k
my sweep = x.cluster_sweep [2,3,4] ward
say sweep.counts
say: sweep.partitions.map: \\labels -> (cluster_groups labels).codes
"""
    out = run(args, tag, program)
    expected = []
    for key, reduce in (("adjusted", median), ("ordinary", mean)):
        reference = case[key]
        expected.extend([case["levels"], case["sizes"], reference["counts"],
                         list(map(defined, reference["ratio"])), reference["scores"],
                         reduce(reference["scores"])])
    expected.extend([[2, 3, 4], list(map(codes, case["ward"]))])
    close(tag, out, expected)
    return len(indices)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("--rscript", default="Rscript")
    parser.add_argument("--write-yu", type=Path)
    args = parser.parse_args()
    data = json.loads(subprocess.check_output(
        [args.rscript, "--vanilla", HERE / "reference_stability.R"], timeout=180
    ))
    count = sum(check(args, i, case) for i, case in enumerate(data["cases"]))
    print(f"{count} resamples matched bluster {data['bluster'][0]} with and without adjustment")
    print(f"{len(data['cases']) * 3} Ward partitions matched R cutree")


if __name__ == "__main__":
    main()

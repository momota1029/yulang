#!/usr/bin/env python3
"""Compare sparse adjacency, including isolates and reciprocal links, with bluster."""

import argparse
import json
from pathlib import Path
import subprocess

from compare import HERE, close, literal, run


def check_case(args, number, case):
    tag = f"graphs_{number:02}"
    ids = case["ids"]
    program = f"""use std::bioc::graphs::*
use std::bioc::neighbors::*
use std::bioc::sparse::*
my ids = {literal(ids)}
say ids.directed_knn_graph.realize
say ids.knn_graph.realize
say ids.snn_graph.realize
say: (ids.snn_graph_by snn_number).realize
say: (ids.snn_graph_by snn_jaccard).realize
"""
    expected = [case["directed"], case["undirected"], *case["shared"]]
    if "x" in case:
        k = len(ids[0])
        program += f"""my x = build_index {literal(case['x'])}
say: (x.make_directed_knn_graph {k}).realize
say: (x.make_knn_graph {k}).realize
say: (x.make_snn_graph {k}).realize
say: (x.make_snn_graph_by snn_number {k}).realize
say: (x.make_snn_graph_by snn_jaccard {k}).realize
"""
        expected = expected * 2
    actual = run(args, tag, program)
    close(tag, actual, expected)
    return len(expected), len(ids)**2 * len(expected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("--rscript", default="Rscript")
    parser.add_argument("--write-yu", type=Path)
    args = parser.parse_args()
    reference = json.loads(subprocess.check_output(
        [args.rscript, "--vanilla", HERE / "reference_graphs.R"], timeout=180
    ))
    counts, cells = zip(*(check_case(args, i, case) for i, case in enumerate(reference["cases"])))
    print(f"{sum(counts)} graphs ({sum(cells)} entries) matched bluster {reference['version'][0]}")


if __name__ == "__main__":
    main()

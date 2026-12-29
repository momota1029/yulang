#!/usr/bin/env python3
"""Compare sparse Yulang matrices to installed R packages on synthetic data."""

import argparse
import json
from itertools import product
from pathlib import Path
import subprocess
import tempfile

from compare import HERE, close, literal, run


def compare_sparse(args, ref):
    data = ref["input"]
    i, j, x = ref["triples"]
    rows, cols = map(literal, ref["selection"])
    program = f"""use std::bioc::sparse::*
use std::bioc::delayed::*
my m = sparse_matrix {len(data)} {len(data[0])} {literal(i)} {literal(j)} {literal(x)}
say m.col_ptr
say m.row_index
say m.values
say: (m.sparse_subset {rows} {cols}).realize
say m.sparse_transpose.realize
say m.row_nonzeros
say m.col_nonzeros
say: m.matvec {literal(list(range(1, len(data[0])+1)))}
say: m.crossprod {literal(list(range(1, len(data)+1)))}
say: (m.sparse_product m.sparse_transpose).realize
say: (m.sparse_transpose.sparse_product m).realize
say: (m.sparse_add m).realize
say: (m.sparse_cbind m).realize
say: (m.sparse_rbind m).realize
say: m.matrix_region 3 2 6 5
say: m.delayed_sparse.matrix_region 3 2 6 5
my merged = m.sparse_add (sparsify {literal(ref["rhs"])})
say merged.col_ptr
say merged.row_index
say merged.values
"""
    expected = [ref[key] for key in ("ptr", "rows", "values", "subset", "transpose")]
    close("sparse storage", run(args, "sparse_algebra", program),
          expected + ref["counts"] + ref["products"] + [ref["region"]]*2 + ref["combined"])

    methods = {
        "Sums2": "sums", "Means2": "means", "Mins": "mins", "Maxs": "maxs",
        "Ranges": "ranges", "Vars": "vars", "Sds": "sds", "Medians": "medians",
        "IQRs": "iqrs", "Mads": "mads", "Counts": "counts 0.0",
        "Quantiles": "quantiles [0.0,0.15,0.5,0.9,1.0]",
        "Ranks": "ranks", "LogSumExps": "log_sum_exps",
    }
    program = ["use std::bioc::matrix::*", "use std::bioc::sparse::*",
               f"my m = sparsify {literal(data)}"]
    names = []
    for axis, size in (("row", len(data[0])), ("col", len(data))):
        weights = literal(list(range(1, size+1)))
        length = len(data) if axis == "row" else len(data[0])
        indices = literal([(i+1) % size for i in range(length)])
        # sparseMatrixStats uses the discrete median for integer weights.
        checks = dict(methods, WeightedMeans="weighted_means " + weights, OrderStats="order_stats 1",
                      Anys="any 0.0", Alls="all 0.0", Collapse="collapse " + indices,
                      WeightedVars="frequency_vars " + weights, WeightedSds="frequency_sds " + weights,
                      WeightedMedians="frequency_medians " + weights, WeightedMads="frequency_mads " + weights)
        for key, method in checks.items():
            program.append(f"say: m.{axis}_{method}")
            names.append(axis + key)
    actual = run(args, "sparse_summaries", "\n".join(program) + "\n")
    for name, value in zip(names, actual, strict=True):
        close(name, value, ref["summaries"][name])
    print(f"CSC, merged columns, regions, selection, products, joins and {len(names)} summaries matched")


def compare_files(args, directory):
    program = [
        "use std::bioc::sparse::*", "use std::bioc::matrix_market::*",
        "my path s = std::text::path::of_bytes (std::text::str::to_bytes s)",
    ]
    for name in ("numeric", "symmetric", "pattern", "empty"):
        program.append(f'my m_{name} = read_mtx (path "{name}.mtx")')
        program.append(f'write_mtx (path "{name}-back.mtx") m_{name}.sparse_transpose')
    program.extend([
        "my limits = sparsify [[5.0e-324,1.7976931348623157e308,-0.1,0.0,1.0e-100,"
        "1.0,1.0000000000000002]]",
        'write_mtx (path "limits.mtx") limits',
    ])
    # Keep file effects out of the host-independent Wasm replay.
    subprocess.run([args.cli, "run"], cwd=directory, input="\n".join(program)+"\n",
                   text=True, check=True, timeout=120)
    subprocess.run([args.rscript, "--vanilla", HERE / "reference_sparse.R",
                    directory, "read"], check=True, timeout=120)
    print("Matrix Market files matched in R, including the two finite binary64 extremes")


def small_scans(args):
    # Every pair of 2-by-3 support patterns. An overlap doubles in the
    # middle column and cancels on either side. Check the representation
    # itself, including repeated pointers around empty columns.
    masks = [[bits[:3], bits[3:]] for bits in product((0.0, 1.0), repeat=6)]
    src = rf"""use std::bioc::sparse::*
my masks = {literal(masks)}
my left = masks.map sparsify
my right = masks.map: \m -> sparsify: m.map: \r -> [-r[0],r[1],-r[2]]
for a in left:
    for b in right:
        my c = a.sparse_add b
        say c.col_ptr
        say c.row_index
        say c.values
"""
    expected = []
    for a, b in product(masks, repeat=2):
        ptr, rows, values = [0], [], []
        for j, sign in enumerate((-1, 1, -1)):
            for i in range(2):
                x = a[i][j] + sign*b[i][j]
                if x:
                    rows.append(i)
                    values.append(x)
            ptr.append(len(rows))
        expected.extend([ptr, rows, values])
    close("merged columns", run(args, "sparse_pairs", src), expected)

    # Include zero extents, starts at the end, and a column with no entries.
    data = [[1, 0, -1], [0, 0, 3], [0, 0, -2], [2, 0, 0]]

    def spans(n):
        return [(i, k) for i in range(n+1) for k in range(n+1-i)]

    windows = [(i, j, h, w) for (i, h), (j, w) in product(spans(len(data)), spans(len(data[0])))]
    src = f"""use std::bioc::sparse::*
use std::bioc::delayed::*
my dense = {literal(data)}
my a = sparsify dense
my b = a.delayed_sparse
my c = delayed_rows dense
for w in {literal(windows)}:
    say: a.matrix_region w[0] w[1] w[2] w[3]
    say: b.matrix_region w[0] w[1] w[2] w[3]
    say: c.matrix_region w[0] w[1] w[2] w[3]
"""
    expected = [[row[j:j+w] for row in data[i:i+h]] for i, j, h, w in windows for _ in range(3)]
    close("rectangular reads", run(args, "sparse_windows", src), expected)
    print(f"{len(masks)**2} additions and {len(windows)} rectangles on three readers matched")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("--rscript", default="Rscript")
    parser.add_argument("--write-yu", type=Path, help="save host-independent scripts")
    args = parser.parse_args()
    args.cli = args.cli.resolve()
    with tempfile.TemporaryDirectory() as directory:
        refs = json.loads(subprocess.check_output(
            [args.rscript, "--vanilla", HERE / "reference_sparse.R", directory, "write"],
            timeout=120))
        print(", ".join(f"{k} {v[0]}" for k, v in refs["versions"].items()))
        compare_sparse(args, refs)
        compare_files(args, directory)
    small_scans(args)


if __name__ == "__main__":
    main()

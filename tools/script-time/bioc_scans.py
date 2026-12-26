"""Compare Bioc matrix reductions and block readers on the same registers."""

import argparse
import json
import os
import tempfile
from pathlib import Path

from compare import collect, compile_worker, summarize

# Each column has one entry in each band of sixteen rows. The
# magnitudes are integers, so Python can compute the reference exactly.
COLUMNS = """use std::bioc::sparse::*
my ptr = (0..128).map: \\j -> 12*j
my rows = (0..<1536).map: \\k -> 16*builtin::int_mod(k,12)+builtin::int_mod(builtin::int_div(k,12),16)
my values = (0..<1536).map: \\k -> 1.0+builtin::int_mod(k,7)
my a = sparse_columns 192 128 ptr rows values
"""

BLOCKS = """my collect acc i block = acc+(sum: block.map sum)
say: m.fold_row_blocks 7 0.0 collect
say: m.fold_col_blocks 5 0.0 collect
"""


def examples():
    common = "use std::stats::*\nuse std::bioc::delayed::*\n"
    total = sum(k % 7 + 1 for k in range(1536))
    reductions = """my u = (0..<128).map: \\i -> 1.0+i
my v = (0..<192).map: \\i -> 1.0+i
say: sum a.row_sums
say: sum a.col_sums
say: sum a.row_means
say: sum a.col_means
say: sum: a.matvec u
say: sum: a.crossprod v
say: sum: (a.sparse_add a).values
"""
    forward = sum((k % 7 + 1) * (k // 12 + 1) for k in range(1536))
    adjoint = sum((k % 7 + 1) * (16 * (k % 12) + k // 12 % 16 + 1) for k in range(1536))
    yield "reduce", common + COLUMNS + reductions, [
        total, total, total / 128, total / 192, forward, adjoint, 2 * total,
    ]
    yield "compressed", common + COLUMNS + "my m = a\n" + BLOCKS, [total, total]
    reader = "my m = delayed 192 128: \\i j -> 1.0*i-j\n"
    yield "delayed", common + reader + BLOCKS, [192 * 128 * 32] * 2


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--cpu", type=int, required=True)
    args = parser.parse_args()
    os.environ["YULANG_CACHE"] = "off"
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        builds = {}
        for label, lib in (("baseline", args.baseline), ("candidate", args.candidate)):
            builds[label] = root / label
            compile_worker(lib, builds[label], "invocations.rs", externs=["mimalloc"], cfgs=["list_counts"])
        for case, source, values in examples():
            path = root / f"{case}.yu"
            path.write_text(source)
            reference = root / f"{case}.txt"
            reference.write_text("".join(f"{float(n)}\n" for n in values))
            params = {label: [path, reference, label] for label in builds}
            records = collect(builds, args.cpu, [case], 1, params)
            for record in records:
                print(json.dumps(record))
            summarize(records, [case])


if __name__ == "__main__":
    main()

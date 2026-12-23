"""Compare exact and randomized PCA on the same synthetic sparse matrix."""
import argparse
import json
import os
import tempfile
from pathlib import Path

from compare import collect, compile_worker
from pipeline import observe, summarize


def inputs():
    n, p = 144, 48
    rows, cols, vals = [], [], []
    for j in range(p):
        size = (9., 6.)[j] if j < 2 else 1 + j/96
        for i, weight in [(j, 1.), (j+p, -0.5), (j+2*p, 0.75), ((j+1) % p, 0.125)]:
            rows.append(i)
            cols.append(j)
            vals.append(size * weight)
    return n, p, rows, cols, vals


def source(fit):
    n, p, rows, cols, values = inputs()
    # Squared singular values of centered X divided by its Frobenius norm
    # squared, as percentages (NumPy full SVD). Test each within 1e-4 pp.
    return f"""use std::bioc::sparse::*
use std::bioc::singular::*
use std::bioc::randomized::*
my x = sparse_matrix {n} {p} {rows} {cols} {values}
my f = {fit}
my close a b = (a-b)*(a-b) < 1.0e-8
say: [close f.variance[0] 42.687333904602184,close f.variance[1] 18.787450770576925]
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("release", type=Path)
    parser.add_argument("--cpu", type=int, required=True)
    args = parser.parse_args()
    os.environ["YULANG_CACHE"] = "off"
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        binary = tmp / "pipeline"
        compile_worker(args.release, binary, "pipeline.rs", externs=["mimalloc"])
        expected = tmp / "expected"
        expected.write_bytes(b"[true, true]\n")
        inputs_by_name = {}
        for key, fit in [("baseline", "run_pca(rank=just 2,x)"),
                         ("candidate", "run_random_pca(2,x)")]:
            path = tmp / f"{key}.yu"
            path.write_text(source(fit), encoding="utf-8")
            inputs_by_name[key] = [path, expected]
        records = collect(dict.fromkeys(inputs_by_name, binary), args.cpu,
                          ["sparse_pca"], 1, inputs_by_name, measure=observe)
    for record in records:
        print(json.dumps(record))
    summarize(records)


if __name__ == "__main__":
    main()

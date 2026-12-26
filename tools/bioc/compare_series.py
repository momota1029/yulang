#!/usr/bin/env python3
"""Check both orientations of matrix summaries against the corresponding R backend."""

import argparse
import json
import random
import subprocess
from pathlib import Path

from compare import HERE, close, literal, run


def checks(case, source):
    for axis in ("row", "col"):
        for op in ("Cumsums", "Cumprods", "Cummins", "Cummaxs", "Prods"):
            yield axis + op, f"{source}.{axis}_{op.lower()}"
        yield axis + "Tabulates", f"{source}.{axis}_tabulates {literal(case['levels'])}"
        yield axis + "Sets", f"{source}.{axis}_set_means {literal(case['groups'])}"
        yield axis + "SetSums", f"{source}.{axis}_set_sums {literal(case['groups'])}"
        for lag in (1, 2):
            key = f"{axis}Diffs{lag}"
            yield key, f"{source}.{axis}_diffs {lag}"
            if source == "m":
                yield key, f"(m.sparse_{axis}_diffs {lag}).realize"
        for op in ("Var", "Sd", "IQR", "Mad"):
            for order in (0, 1, 2):
                yield f"{axis}{op}Diffs{order}", f"{source}.{axis}_{op.lower()}_diffs {order}"


def verify(args, i, case, source, expected):
    code = [
        "use std::bioc::*",
        "use std::bioc::delayed::*",
        "use std::bioc::sparse::*",
        "use std::bioc::series::*",
        f"my a = assay_array {literal(case['values'])}",
        "my d = delayed_array a",
        "my m = sparsify_array a",
    ]
    pairs = list(checks(case, source))
    if set(expected) != {key for key, _ in pairs}:
        raise AssertionError("matrix reference and call sets differ")
    code += [f"say: {call}" for _, call in pairs]
    name = f"series_{i}_{source}"
    values = run(args, name, "\n".join(code) + "\n")
    for (key, call), result in zip(pairs, values, strict=True):
        close(f"{name} {call}", result, expected[key])
    return len(values)


def check_compressed(args):
    """Use exact integer arithmetic and inspect the CSC buffers, even at a zero extent."""
    rng = random.Random(738)
    total = 0
    for n, p in ((0, 0), (0, 3), (4, 0), (1, 5), (7, 1), (3, 7), (9, 5), (8, 8)):
        data = [[rng.choice((0, 0, 0, 0, 1, 1, -1, -3, 4)) for _ in range(p)] for _ in range(n)]
        if n > 1:
            data[-1] = data[0][:]
        if p > 1:
            for row in data:
                row[1] = row[0]
        stored = [(i, j, x) for i, row in enumerate(data) for j, x in enumerate(row) if x]
        rng.shuffle(stored)
        args_in = " ".join(literal([v[k] for v in stored]) for k in range(3))
        code = [
            "use std::bioc::sparse::*",
            "use std::bioc::series::*",
            f"my m = sparse_matrix {n} {p} {args_in}",
        ]
        expected = []
        for axis, size in (("col", n), ("row", p)):
            for lag in sorted({1, 2, max(size - 1, 1), max(size, 1), size + 3}):
                di, dj = (lag, 0) if axis == "col" else (0, lag)
                h, w = max(n - di, 0), max(p - dj, 0)
                ptr, rows, values = [0], [], []
                for j in range(w):
                    for i in range(h):
                        x = data[i + di][j + dj] - data[i][j]
                        if x:
                            rows.append(i)
                            values.append(x)
                    ptr.append(len(rows))
                name = f"d{len(expected)}"
                code += [
                    f"my {name} = m.sparse_{axis}_diffs {lag}",
                    f"say: [{name}.rows,{name}.cols,{name}.nnzero]",
                    f"say: {name}.col_ptr",
                    f"say: {name}.row_index",
                    f"say: {name}.values",
                ]
                expected.extend(([h, w, len(rows)], ptr, rows, values))
        name = f"series_sparse_{n}_{p}"
        results = run(args, name, "\n".join(code) + "\n")
        for i, (got, want) in enumerate(zip(results, expected, strict=True)):
            if got != want:
                raise AssertionError(f"{name} output {i}: {got} vs {want}")
        total += len(expected) // 4
    return total


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("--rscript", default="Rscript")
    parser.add_argument("--write-yu", type=Path)
    args = parser.parse_args()
    ref = [args.rscript, "--vanilla", HERE / "reference_series.R"]
    cases = json.loads(subprocess.check_output(ref, timeout=180))
    total = 0
    for i, case in enumerate(cases):
        for source, expected in case["results"].items():
            total += verify(args, i, case, source, expected)
    print(f"{total} cumulative, difference, tabulation and group results matched MatrixGenerics")
    print(f"{check_compressed(args)} compressed differences matched exact coordinates")


if __name__ == "__main__":
    main()

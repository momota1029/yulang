#!/usr/bin/env python3
"""Check explicit presence against MatrixGenerics, including implicit zeros and unreadable cells."""

import argparse
import json
import subprocess
from pathlib import Path

from compare import HERE, close, literal, run, transpose


def checks(n, p, source, unique):
    for axis in ("row", "col"):
        yield axis + "AnyNAs", f"x.{axis}_any_missing"
        for op in (
            "Sums",
            "Means",
            "Sums2",
            "Means2",
            "Vars",
            "Sds",
            "Mins",
            "Maxs",
            "Medians",
            "IQRs",
            "Mads",
        ):
            yield axis + op, f"x.{axis}_observed_{op.lower().removesuffix('2')}"
        yield axis + "Quantiles", f"x.{axis}_observed_quantiles [0.0,0.25,0.75,1.0]"
        weights = literal(list(range(1, 1 + (p if axis == "row" else n))))
        for op in ("Means", "Vars", "Sds", "Medians", "Mads"):
            repeat = op in ("Vars", "Sds") or (source == "m" and op in ("Medians", "Mads"))
            method = "frequency" if repeat else "weighted"
            if op in ("Medians", "Mads") and not repeat and not unique:
                weights = literal([1] * (p if axis == "row" else n))
            yield axis + "Weighted" + op, f"x.{axis}_observed_{method}_{op.lower()} {weights}"


def verify(args, i, case, source, expected):
    values = case["values"]
    present = case["present"]
    n, p = len(values), len(values[0])
    absent = [(r, c) for r, row in enumerate(present) for c, bit in enumerate(row) if not bit]
    absent.reverse()
    if absent:
        absent.append(absent[0])
    rows = literal([r for r, _ in absent])
    cols = literal([c for _, c in absent])
    setup = [
        "use std::bioc::*",
        "use std::bioc::missing::*",
        "use std::bioc::delayed::*",
        "use std::bioc::sparse::*",
        f"my a = assay_array {literal(values)}",
        f"my present = {literal(present)}",
    ]
    if source == "a":
        setup.append("my x = a.with_presence present")
    elif source == "m":
        setup += [
            f"my mask = sparse_matrix {n} {p} {rows} {cols} {literal([-1.0] * len(absent))}",
            "my x = (sparsify_array a).with_missing_pattern mask",
        ]
    elif source == "d":
        setup += [
            f"my d = delayed {n} {p}: \\r c ->",
            '    if present[r][c]: a[r][c] else: builtin::abort "masked measurement read"',
            f"my x = d.with_missing {rows} {cols}",
        ]
    else:
        raise ValueError(source)
    pairs = list(checks(n, p, source, case["unique"][0]))
    if set(expected) != {key for key, _ in pairs}:
        raise AssertionError("matrix reference and call sets differ")
    targets = [(call, expected[key]) for key, call in pairs]
    for axis, masks in (("row", present), ("col", transpose(present))):
        targets.append((f"x.{axis}_missing_counts", [row.count(False) for row in masks]))
        targets.append((f"x.complete_{axis}_indices", [k for k, row in enumerate(masks) if all(row)]))
    for axis, weights in (("row", list(range(n))), ("col", list(range(p)))):
        replaced = [
            [v if present[r][c] else (r if axis == "row" else c) for c, v in enumerate(row)]
            for r, row in enumerate(values)
        ]
        targets.append((f"(x.fill_masked_{axis}s {literal(weights)}).realize", replaced))
    order = [n - 1, 0, 2, 0]
    pick = [1, 0, 1, p - 1]
    block = [[values[r][c] if present[r][c] else -17 for c in pick] for r in order]
    targets.append(
        (
            f"((x.masked_subset {literal(order)} {literal(pick)}).masked_transpose.fill_masked (-17.0)).realize",
            transpose(block),
        )
    )
    program = "\n".join(setup + [f"say: {call}" for call, _ in targets]) + "\n"
    name = f"missing_{i}_{source}"
    got = run(args, name, program)
    for (call, want), result in zip(targets, got, strict=True):
        close(f"{name} {call}", result, want)
    return len(pairs), len(targets) - len(pairs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("--rscript", default="Rscript")
    parser.add_argument("--write-yu", type=Path)
    args = parser.parse_args()
    ref = [args.rscript, "--vanilla", HERE / "reference_missing.R"]
    cases = json.loads(subprocess.check_output(ref, timeout=180))
    reductions = selections = 0
    for i, case in enumerate(cases):
        for source, expected in case["results"].items():
            a, b = verify(args, i, case, source, expected)
            reductions += a
            selections += b
    print(f"{reductions} observed summaries matched MatrixGenerics")
    print(f"{selections} mask counts, selections and replacements matched Python")


if __name__ == "__main__":
    main()

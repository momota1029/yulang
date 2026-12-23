#!/usr/bin/env python3
"""Check missing-value summaries against MatrixGenerics and held-out projections against R."""

import argparse
import json
import subprocess
from itertools import permutations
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
        for op in ("Medians", "Mads"):
            yield axis + "Weighted" + op + "R", f"x.{axis}_observed_weighted_{op.lower()}_r {weights}"
        for op in ("Means", "Vars", "Sds", "Medians", "Mads"):
            repeat = op in ("Vars", "Sds") or (source == "m" and op in ("Medians", "Mads"))
            method = "frequency" if repeat else "weighted"
            if op in ("Medians", "Mads") and not repeat and not unique:
                weights = literal([1] * (p if axis == "row" else n))
            yield axis + "Weighted" + op, f"x.{axis}_observed_{method}_{op.lower()} {weights}"


def setup_matrix(case, source):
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
        "use std::stats::*",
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
    return setup


def verify_observed(args, i, case, source):
    setup = setup_matrix(case, source)
    targets = []
    for axis, ref in case["observed"].items():
        for name, value in ref.items():
            method = f"x.{axis}_observed_{name}"
            if isinstance(value, dict):
                op = "estimates 3 mean" if name == "custom" else name + "_estimates"
                key = axis + "_" + name
                setup.append(f"my {key} = x.{axis}_{op}")
                targets += [(f"{key}.{field}", want) for field, want in value.items()]
                continue
            if name == "nobs":
                method = f"x.{axis}_nobs"
            elif name in ("counts", "any", "all"):
                method += " 0.0"
            elif name == "tabulates":
                method += " [0.0,2.0,0.0,-1.0]"
            elif name == "ranks":
                method = f"({method}.fill_masked (-1.0)).realize"
            elif name == "order_stats":
                method += " 1"
            targets.append((method, value))
    program = "\n".join(setup + [f"say: {call}" for call, _ in targets]) + "\n"
    name = f"observed_{i}_{source}"
    got = run(args, name, program)
    for (call, want), result in zip(targets, got, strict=True):
        close(f"{name} {call}", result, want)
    return len(targets)


def verify(args, i, case, source, expected):
    values, present = case["values"], case["present"]
    n, p = len(values), len(values[0])
    setup = setup_matrix(case, source)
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


def verify_projection(args, case, scaled):
    """Fit once on the training sites, then impute and project in every column order."""
    tag = "scaled" if scaled else "centered"
    ref = case[tag]
    orders = list(permutations((1, 2, 3)))
    src = f"""use std::stats::*
use std::stats::frame::*
use std::stats::table::*
use std::bioc::missing::*
use std::bioc::delayed::*
use std::bioc::pcatools::*
my training = {literal(case["training"])}
my channels = [1,2,3]
my ids = gather channels training[0]
my readings = training.masked_table_at channels
my means = readings.col_observed_means
my complete = readings.fill_masked_cols means
my features = [["channel"]]+(ids.map: \\id -> [id])
my sites = [["site"]]+((column_at 0 training).map: \\id -> [id])
my fit = annotated_pca(scale={literal(scaled)},block_size=2,rank=just 2,features,sites,complete.delayed_transpose)
say means
say fit.variance
say fit.loadings
my project future =
    my incoming = gather channels future[0]
    my replacements = gather (match_keys ids incoming) means
    my held = (future.masked_table_at channels).fill_masked_cols replacements
    say replacements
    say: fit.project_source incoming held.delayed_transpose
"""
    for order in orders:
        rows = [[row[j] for j in (0, *order)] for row in case["future"]]
        src += f"project {literal(rows)}\n"
    means, variance, loadings, *predictions = run(args, f"missing_{tag}", src)
    close(tag + " training means", means, case["means"])
    close(tag + " variance", variance, ref["variance"])
    # The two retained components have distinct nonzero variances.
    # Use the same sign for a loading vector and all its predictions.
    signs = []
    for axis, target in zip(transpose(loadings), transpose(ref["loadings"]), strict=True):
        sign = 1 if sum(a * b for a, b in zip(axis, target, strict=True)) >= 0 else -1
        close(tag + " loading", axis, [sign * x for x in target])
        signs.append(sign)
    expected = [[v * s for v, s in zip(row, signs, strict=True)] for row in ref["scores"]]
    for order, replacements, scores in zip(orders, predictions[::2], predictions[1::2], strict=True):
        label = f"{tag} {order}"
        close(label + " replacements", replacements, [case["means"][j - 1] for j in order])
        close(label + " scores", scores, expected)
    return len(orders)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("--rscript", default="Rscript")
    parser.add_argument("--write-yu", type=Path)
    args = parser.parse_args()
    ref = [args.rscript, "--vanilla", HERE / "reference_missing.R"]
    reference = json.loads(subprocess.check_output(ref, timeout=180))
    reductions = selections = 0
    for i, case in enumerate(reference["cases"]):
        for source, expected in case["results"].items():
            a, b = verify(args, i, case, source, expected)
            reductions += a
            selections += b
    print(f"{reductions} observed summaries matched MatrixGenerics")
    print(f"{selections} mask counts, selections and replacements matched Python")
    observed = sum(
        verify_observed(args, i, case, source)
        for i, case in enumerate([*reference["cases"], reference["edge"]])
        for source in ("a", "m", "d")
    )
    print(f"{observed} observed reductions, ranks and estimate fields matched R")
    count = sum(verify_projection(args, reference["projection"], scaled) for scaled in (False, True))
    print(f"{count} projections after training-only imputation matched R prcomp and predict")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Run synthetic Bioconductor comparisons with the bundled Yulang CLI."""

import argparse
import csv
import json
import math
from itertools import accumulate
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
RTOL = 2e-10
ATOL = 2e-12


def close(label, actual, expected):
    if isinstance(expected, list):
        if not isinstance(actual, list) or len(actual) != len(expected):
            raise AssertionError(f"{label} shape {actual!r} vs {expected!r}")
        for i, (x, y) in enumerate(zip(actual, expected)):
            close(f"{label}[{i}]", x, y)
    elif isinstance(expected, bool):
        if actual is not expected:
            raise AssertionError(f"{label} mask {actual!r} vs {expected!r}")
    elif type(actual) is int and type(expected) is int:
        if actual != expected:
            raise AssertionError(f"{label} integer {actual} vs {expected}")
    elif isinstance(actual, bool) or not math.isclose(actual, expected, abs_tol=ATOL, rel_tol=RTOL):
        raise AssertionError(f"{label} {actual!r} vs {expected!r}")


def literal(x):
    return json.dumps(x, allow_nan=False, separators=(",", ":"))


def run(args, name, program, cwd=None):
    if args.write_yu and cwd is None:
        args.write_yu.mkdir(exist_ok=True, parents=True)
        (args.write_yu / f"{name}.yu").write_text(program, encoding="utf-8")
    cli = Path(args.cli).resolve() if cwd and Path(args.cli).is_file() else args.cli
    result = subprocess.run([cli, "run"], input=program, text=True, capture_output=True, cwd=cwd)
    if result.returncode:
        raise RuntimeError(f"{name}\n{result.stderr}")
    return [json.loads(line) for line in result.stdout.splitlines()]


def transpose(rows):
    return [list(row) for row in zip(*rows, strict=True)]


def h5_input(path, rows, cols, values, *, r_order):
    """External PCA input. Import optional packages only for --hdf5."""
    import h5py
    import numpy as np

    x = np.asarray(values, dtype="f8")
    if x.shape != (len(rows), len(cols)):
        raise ValueError(f"unexpected feature input {x.shape}")
    with h5py.File(path, "w") as handle:
        data = handle.create_dataset("matrix", data=x.T if r_order else x, compression="gzip")
        # HDF5Array reverses the stored data axes and keeps dimension
        # scales in logical order, even on rectangular inputs.
        for axis, names in enumerate((rows, cols)):
            ids = handle.create_dataset(f"names/{axis}", data=names, dtype=h5py.string_dtype("utf-8"))
            ids.make_scale("dimnames" if r_order else ("row_ids", "col_ids")[axis])
            data.dims[axis].attach_scale(ids)


def contributions(left, right, group):
    return [[math.fsum(u[i]*v[i] for i in group) for v in right] for u in left]


def check_fit(args, i, case, block_size=None):
    options = [f"{key}={literal(case[key][0])}" for key in ("center", "scale", "transposed")]
    if case["rank"] is not None:
        options.append(f"rank=just {case['rank'][0]}")
    if case["remove"] is not None:
        options.append(f"remove_var=just {float(case['remove'][0])}")
    data = transpose(case["input"]) if case["transposed"][0] else case["input"]
    tag = f"pca_{i:02}"
    order = list(reversed(range(len(data))))
    inputs = f"my m = {literal(case['input'])}"
    if block_size is None:
        fit = f"pca_tools({', '.join(options)}, m)"
        new_data = f"matrix_experiment {literal(data)}"
        project = f"fit.project_assay 0 (new_data.take_features {literal(order)})"
    else:
        tag = f"source_{tag}"
        inputs = "use std::bioc::sparse::*\n" + inputs
        fit = f"pca_source({', '.join(options)}, block_size={block_size}, sparsify m)"
        new_data = f"sparsify {literal([data[i] for i in order])}"
        project = f"fit.project_source {literal([str(i) for i in order])} new_data"
    targets = [0.0, 50.0, 80.0, 95.0, 99.99]
    src = f"""use std::bioc::*
use std::bioc::pcatools::*
{inputs}
my fit = {fit}
my new_data = {new_data}
say fit.kept
say fit.sdev
say fit.variance
say fit.rotated
say fit.loadings
say: {project}
say: fit.reconstruct.assay_at 0
my count p = case fit.components_for_variance p:
    nil -> -1
    just n -> n
say: {literal(targets)}.map count
"""
    *raw, counts = run(args, tag, src)
    cumulative = list(accumulate(case["variance"], initial=0.0))
    expected = [next((k for k, v in enumerate(cumulative) if v >= p), -1) for p in targets]
    close(tag + " component counts", counts, expected)
    return compare_fit(tag, data, case, raw)


def check_feature_files(args, cases):
    # Use real files only for the native comparisons. The browser
    # replay directory intentionally contains host-independent programs.
    report = """say fit.kept
say fit.sdev
say fit.variance
say fit.rotated
say fit.loadings
say projected.rotated
say: fit.reconstruct.assay_at 0
"""
    with tempfile.TemporaryDirectory(prefix="yu-feature-pca-") as name:
        root = Path(name)
        for i, case in enumerate(cases):
            data = transpose(case["input"]) if case["transposed"][0] else case["input"]
            keys = [f"feature, {j}" for j in range(len(data))]
            samples = [f"s{j}" for j in range(len(data[0]))]
            with (root / "input.csv").open("w", encoding="utf-8", newline="") as f:
                writer = csv.writer(f)
                writer.writerow([""] + samples)
                writer.writerows([key] + row for key, row in zip(keys, data, strict=True))
            with (root / "new.tsv").open("w", encoding="utf-8", newline="") as f:
                writer = csv.writer(f, delimiter="\t")
                writer.writerow(["id"] + samples)
                writer.writerow(["extra"] + [0] * len(samples))
                for j in reversed(case["kept"]):
                    writer.writerow([keys[j]] + data[j])
            options = [f"{key}={literal(case[key][0])}" for key in ("center", "scale")]
            options.append(f"block_size={(1, 3, 64)[i % 3]}")
            if case["rank"] is not None:
                options.append(f"rank=just {case['rank'][0]}")
            if case["remove"] is not None:
                options.append(f"remove_var=just {float(case['remove'][0])}")
            src = f"""use std::bioc::*
use std::bioc::files::*
use std::bioc::pcatools::*
use std::bioc::pcatools_file::*
my path s = std::text::path::of_bytes: std::text::str::to_bytes s
my m = csv_matrix(path "input.csv")
my fit = pca_feature_file({', '.join(options)},m)
my projected = fit.project_feature_file: tsv_matrix(path "new.tsv")
""" + report
            tag = f"feature_file_{i:02}"
            raw = run(args, tag, src, cwd=root)
            compare_fit(tag, data, case, raw)
            if args.hdf5:
                # Exercise both logical orientations. A missing extra
                # feature must not be fetched during model projection.
                order = list(reversed(case["kept"]))
                h5_input(root / "fit.h5", keys, samples, data, r_order=True)
                h5_input(root / "new.h5", ["extra"] + [keys[j] for j in order], samples,
                         [[math.nan] * len(samples)] + [data[j] for j in order], r_order=False)
                source = f"""use std::bioc::*
use std::bioc::hdf5::*
use std::bioc::pcatools::*
use std::bioc::pcatools_hdf5::*
my path s = std::text::path::of_bytes: std::text::str::to_bytes s
my train = open_h5(hdf5array=true,path "fit.h5")
my future = open_h5(path "new.h5")
my fit = pca_h5({', '.join(options)},train)
train.close_h5
my projected = fit.project_h5 future
future.close_h5
""" + report
                label = f"hdf5_{i:02}"
                compare_fit(label, data, case, run(args, label, source, cwd=root))


def compare_fit(tag, data, case, raw):
    kept, sdev, variance, scores, loadings, projected, reconstruction = raw
    close(tag + " kept", kept, case["kept"])
    close(tag + " sdev", sdev, case["sdev"])
    close(tag + " percent", variance, case["variance"])
    close(tag + " projection", projected, scores)
    axes = transpose(loadings)
    # Component signs are arbitrary. Compare a single sign for the
    # paired loadings and scores. A null direction has no unique basis.
    signs = []
    for j, axis in enumerate(axes):
        for k, other in enumerate(axes):
            dot = math.fsum(a*b for a, b in zip(axis, other, strict=True))
            close(f"{tag} orthogonal {j},{k}", dot, float(j == k))
        ref = [row[j] for row in case["loadings"]]
        sign = 1 if sum(a*b for a, b in zip(axis, ref, strict=True)) >= 0 else -1
        signs.append(sign)
    first = 0
    while first < len(sdev):
        end = first + 1
        # A repeated singular value determines a subspace, not its basis.
        # Compare whole untruncated groups by projector and contribution.
        while end < len(sdev) and math.isclose(case["sdev"][end], case["sdev"][first], rel_tol=1e-12):
            end += 1
        group = range(first, end)
        if sdev[first] <= 1e-12*sdev[0]:
            for j in group:
                close(f"{tag} negligible scores {j}", [row[j] for row in scores],
                      [0.0]*len(case["scores"]))
        elif end == first + 1:
            j = first
            close(f"{tag} axis {j}", axes[j], [signs[j]*row[j] for row in case["loadings"]])
            close(f"{tag} scores {j}", [row[j] for row in scores],
                  [signs[j]*row[j] for row in case["scores"]])
        else:
            close(f"{tag} projector {group}", contributions(loadings, loadings, group),
                  contributions(case["loadings"], case["loadings"], group))
            close(f"{tag} contribution {group}", contributions(scores, loadings, group),
                  contributions(case["scores"], case["loadings"], group))
        first = end
    if len(sdev) == min(len(data[0]), len(kept)):
        close(tag + " reconstruction", reconstruction, [data[j] for j in kept])
    return signs


def check_accessors(args, refs, signs):
    # Include reordered components and a single column. The Yulang CLI
    # prints bare strings, so check the length and each label in Yulang.
    src = ["use std::bioc::pcatools::*", f"my fit = pca_tools({literal(refs['cases'][0]['input'])})"]
    expected = []
    for i, sample in enumerate(refs["accessors"]):
        ids, labels = sample["ids"], sample["labels"]
        checks = [f"names{i}[{j}] == {literal(label)}" for j, label in enumerate(labels)]
        src += [
            f"my names{i} = fit.get_components {literal(ids)}",
            f"say: builtin::length names{i}",
            f"say: [{','.join(checks)}]",
            f"say: fit.get_vars {literal(ids)}",
            f"say: fit.get_loadings {literal(ids)}",
            f"my profile{i} = fit.loading_profile {literal(ids)} 3",
            f"say profile{i}.indices",
            f"say profile{i}.loadings",
            f"say profile{i}.contributions",
            f"say profile{i}.covered",
        ]
        oriented = [[v * signs[j] for v, j in zip(row, ids, strict=True)] for row in sample["loadings"]]
        expected += [
            len(labels),
            [True] * len(labels),
            sample["variance"],
            oriented,
            sample["top"],
            [oriented[j] for j in sample["top"]],
            sample["contributions"],
            sample["covered"],
        ]
    close("component accessors", run(args, "pca_accessors", "\n".join(src) + "\n"), expected)


def check_selection(args, refs, signs):
    scree, pa, corr = refs["scree"], refs["parallel"], refs["correlations"]
    matrix = literal(refs["cases"][0]["input"])
    src = f"""use std::bioc::*
use std::bioc::pcatools::*
my m = {matrix}
my metadata = [["id","temp","score","fixed"],["3","2.3","5.8","2"],["0","1.5","NA","2"],["2","4","-2.2","2"],["1","-8","1.9","2"]]
my e = (matrix_experiment m).with_col_data metadata
my fit = e.assay_pca 0
my mp = fit.choose_marchenko_pastur 2.5
my gd = fit.choose_gavish_donoho 2.5
my curves:list (list float) = {literal(scree['curves'])}
say: curves.map find_elbow_point
say [mp.n,mp.limit]
say [gd.n,gd.limit]
my wide = pca_tools({literal(refs["cases"][6]["input"])})
my wide_mp = wide.choose_marchenko_pastur 2.5
my wide_gd = wide.choose_gavish_donoho 2.5
say [wide_mp.n,wide_mp.limit]
say [wide_gd.n,wide_gd.limit]
my choice = parallel_selection 0.25 {literal(pa["observed"])} {literal(pa["permuted"])}
say choice.n
my trial = parallel_assay_pca(rank=just 2, threshold=0.25, 33, 5, 0, e)
say trial.permuted
say trial.seed
my scaled = parallel_pca(rank=just 2, scale=true, remove_var=just 0.2, 33, 3, m)
say scaled.permuted
my r = fit.eigencor [0,1] [1,2]
say r.estimates
say r.p_values
say r.adjusted
my masked = fit.eigencor [0,1,3] [1,2,3]
say masked.present
say masked.n
"""
    expected = [
        scree["elbows"], scree["mp"], scree["gd"], scree["wide_mp"], scree["wide_gd"],
        pa["n"][0], pa["reference"], pa["seed"][0], pa["scaled"],
        [[signs[i]*x for x in row] for i, row in enumerate(corr["estimates"])],
        corr["p"], corr["q"], [[True, True, False]]*2 + [[False]*3], [[4, 3, 4]]*3,
    ]
    close("selection and correlations", run(args, "selection", src), expected)


def check_experiments(args, refs):
    matrix = literal(refs["cases"][0]["input"])
    src = f"""use std::bioc::*
use std::bioc::single_cell::*
use std::bioc::multi_assay::*
use std::stats::table::*
my m = {matrix}
my meta = [["id","temp"],["2","4"],["1","-8"],["0","1.5"],["3","2.3"]]
my rd = [["id","code"],["0","1"],["1","2"],["2","3"],["3","4"],["4","5"]]
my other = m.map: \\row -> row.map: \\x -> x+2.0
my e = ((matrix_experiment m).with_row_data rd).with_col_data meta
my se = e.add_assay other
my alt = (e.take_features [1,2]).take_samples [3,1,2,0]
my sc = (single_cell se).add_alt_exp alt
my v = sc.add_reduced_dim ["1","3","0","2"] [[2,6],[4,8],[1,5],[3,7]]
my sub = v.subset_cells [4,2,0] [3,1]
say: sub.assay_at 0
say: sub.assay_at 1
say: required_column_at 1 sub.main.row_data
say: required_column_at 1 sub.main.col_data
say: sub.reduced_dim_at 0
say: sub.alt_exp_at(0).assay_at 0
my keyed = ((matrix_experiment m).annotate_samples meta).annotate_features rd
my dims = v.with_reduced_dim_at 0 ["2","1","3","0"] [[3,7],[2,6],[4,8],[1,5]]
my chosen = (dims.with_alt_exp_at 0 alt).subset_ids ["4","2","0"] ["3","1"]
say: chosen.reduced_dim_at 0
say: chosen.alt_exp_at(0).assay_at 0
my part = keyed.subset_ids ["4","2","0"] ["3","1"]
say: part.assay_at 0
say: required_column_at 1 part.feature_annotations
say: required_column_at 1 part.sample_annotations
my a = summarized ["x","y"] ["a","b","c","d"] [[1,3,5,7],[2,4,6,8]]
my b = summarized ["x","y"] ["e","f","g"] [[1,3,5],[2,4,6]]
my data = [["id","score"],["p0","5"],["p1","3"],["p2","4"],["p3","9"]]
my first = [["col","p"],["b","p0"],["a","p1"],["d","p2"],["c","p1"]]
my second = [["col","p"],["e","p2"],["g","p3"],["f","p1"]]
my multi = multi_assay_by data [a,b] [first,second]
say multi.complete_primaries
say multi.primary_counts
my ordered = multi.select_primaries [2,1]
say: ordered.experiment_at(0).assay_at 0
say: ordered.experiment_at(1).assay_at 0
my merged = multi.intersect_columns.merge_replicates
say: merged.experiment_at(0).assay_at 0
say: merged.experiment_at(1).assay_at 0
my labels = [["key"],["p0"],["p1"],["p2"],["p3"]]
my primary = (multi.with_primary_data labels).annotate_primaries data
my scores i = required_column_at 1 (primary.annotated_experiment_at i).sample_annotations
say: scores(0)+scores(1)
my by_id = primary.select_primary_ids ["p2","p1"]
say: by_id.experiment_at(0).assay_at 0
say: by_id.experiment_at(1).assay_at 0
"""
    expected = [refs["subset"][k] for k in ("first", "second", "features", "samples", "view", "alternative")]
    expected += [refs["subset"][k] for k in ("view", "alternative", "first", "features", "samples")]
    expected += [refs["multi"][k] for k in ("complete", "counts", "first", "second", "merged_a", "merged_b")]
    expected += [refs["multi"][k] for k in ("scores", "first", "second")]
    close("experiments", run(args, "experiments", src), expected)


def check_views(args, refs):
    matrix = literal(refs["cases"][0]["input"])
    src = f"""use std::bioc::*
use std::bioc::delayed::*
use std::bioc::views::*
use std::bioc::sparse::*
use std::stats::table::*
my m = delayed_rows {matrix}
my b = compress_matrix: m.delayed_map (\\x -> if x < 7.0: 0.0 else: x)
my rd = [["id","code"],["0","1"],["1","2"],["2","3"],["3","4"],["4","5"]]
my cd = [["id","temp"],["0","1.5"],["1","-8"],["2","4"],["3","2.3"]]
my layers = (source_experiment rd cd b).add_source (m.delayed_map (\\x -> 2.0*x))
my selected = subset_experiment [4,2,0] [3,1] layers
say selected.as_experiment.assays
say: required_column_at 1 selected.row_data
say: required_column_at 1 selected.col_data
my right = layers.subset_experiment [3,1,2,4,0] [2,3]
my down = layers.subset_experiment [2,3,4] [2,1,0,3]
say: (combine_samples (layers.take_samples [0,1]) right).as_experiment.assays
say: (combine_features (layers.take_features [0,1]) down).as_experiment.assays
"""
    names = ("selected", "features", "samples", "columns", "rows")
    close("assay views", run(args, "assay_views", src), [refs["views"][k] for k in names])


def check_matrix(args, refs):
    rows = refs["cases"][0]["input"]
    calls = {
        "Sums2": "sums", "Means2": "means", "Vars": "vars", "Sds": "sds",
        "Medians": "medians", "Mins": "mins", "Maxs": "maxs", "Ranges": "ranges",
        "IQRs": "iqrs", "Mads": "mads", "Quantiles": "quantiles [0.1,0.5,0.9]",
        "Ranks": "ranks", "Counts": "counts 7.0", "LogSumExps": "log_sum_exps",
    }
    src = ["use std::bioc::*", "use std::bioc::matrix::*", "use std::bioc::delayed::*",
           f"my e = matrix_experiment {literal(rows)}", "my m = e.assay_array_at 0"]
    expected = []
    lazy = [*src[:-1], r"my m = (delayed_assay 0 e).delayed_map (\x -> x*2.0)"]
    delayed = []
    for axis, length in (("row", len(rows[0])), ("col", len(rows))):
        weights = literal([float(i+1) for i in range(length)])
        counts = literal(list(range(1, length + 1)))
        size = len(rows) if axis == "row" else len(rows[0])
        indices = literal([(i+1) % length for i in range(size)])
        methods = dict(calls, WeightedMeans="weighted_means " + weights,
                       OrderStats="order_stats 1", Anys="any 7.0", Alls="all 7.0",
                       Collapse="collapse " + indices, WeightedVars="frequency_vars " + counts,
                       WeightedSds="frequency_sds " + counts,
                       WeightedMedians="weighted_medians " + weights, WeightedMads="weighted_mads " + weights)
        for suffix, method in methods.items():
            src.append(f"say: m.{axis}_{method}")
            expected.append(refs["matrix"][axis+suffix])
            lazy.append(src[-1])
            delayed.append(refs["delayed"][axis+suffix])
    src.extend(["my lazy = (delayed_assay 0 e).delayed_map (\\x -> x*2.0)",
                "my block = lazy.delayed_subset [4,1] [2,0,2]",
                "say block.delayed_transpose.realize",
                "my reader = delayed_assay 0 e",
                r"say: reader.map_row_blocks 2: \i rows -> rows.row_sums",
                r"say: reader.fold_row_blocks 2 []: \a i rows -> a+[rows.row_sums]",
                r"say: reader.map_col_blocks 3: \i rows -> rows.row_sums",
                r"say: reader.fold_col_blocks 3 []: \a i rows -> a+[rows.row_sums]"])
    expected += [refs["block"], refs["blocks"], refs["blocks"]]
    expected += [refs["column_blocks"], refs["column_blocks"]]
    close("delayed summaries", run(args, "delayed", "\n".join(lazy)+"\n"), delayed)
    close("matrix summaries", run(args, "matrix", "\n".join(src)+"\n"), expected)


def check_intervals(args, refs):
    def interval(x):
        starts, widths = x
        return f"iranges {literal(starts)} {literal(widths)}"

    for i, case in enumerate(refs["intervals"]):
        src = f"""use std::bioc::vectors::*
use std::bioc::ranges::*
my a = {interval(case["a"])}
my b = {interval(case["b"])}
my h = a.find_overlaps b
my coordinates(x: integer_ranges) = [x.starts,x.widths]
my encoded(r: integer_rle) = [r.values,r.lengths]
say h.queries
say h.subjects
say h.query_counts
say: a.count_overlaps b
say: a.overlaps_any b
say: coordinates a.reduce_ranges
say: coordinates a.disjoin_ranges
say: coordinates: a.gaps (-2) 16
say: coordinates: a.range_union b
say: coordinates: a.intersect_ranges b
say: coordinates: a.setdiff_ranges b
say: encoded a.coverage
say: encoded: a.weighted_coverage 1 17 {literal(case["weights"])}
"""
        keys = ["q", "s", "counts", "counts", "any", "reduced", "disjoint", "gaps",
                "union", "intersection", "difference", "coverage", "weighted"]
        actual = run(args, f"interval_{i:02}", src)
        for key, value in zip(keys, actual, strict=True):
            close(f"interval {i} {key}", value, case[key])

    src = """use std::bioc::vectors::*
my x = runs [3,2,1,1,4] [2,0,3,1,1]
my sub = x.window_runs 1 4
say [x.values,x.lengths]
say [sub.values,sub.lengths]
say x.decode_runs
say x.sum_runs
"""
    values = [refs["encoded"][k] for k in ("full", "window", "decoded")] + [refs["encoded"]["total"][0]]
    close("integer runs", run(args, "runs", src), values)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", help="path to the yulang binary")
    parser.add_argument("--rscript", default="Rscript")
    parser.add_argument("--hdf5", action="store_true", help="also check native HDF5 fits with h5py and NumPy")
    parser.add_argument("--write-yu", type=Path, help="keep generated programs for Wasm replay")
    args = parser.parse_args()
    refs = json.loads(subprocess.check_output([args.rscript, "--vanilla", HERE / "reference.R"]))
    print(", ".join(f"{k} {v[0]}" for k, v in refs["versions"].items()))
    signs = [check_fit(args, i, case) for i, case in enumerate(refs["cases"])]
    print(f"{len(signs)} PCA fits matched, including projection and orthogonality")
    for i, case in enumerate(refs["cases"]):
        check_fit(args, i, case, block_size=(1, 3, 64)[i % 3])
    print(f"{len(signs)} blockwise sparse PCA fits matched the same PCAtools references")
    check_feature_files(args, refs["cases"])
    print(f"{len(signs)} native feature files matched PCAtools and projected reordered rows")
    if args.hdf5:
        print(f"{len(signs)} HDF5 fits matched PCAtools and projected reordered rows")
    check_accessors(args, refs, signs[0])
    print("Reordered and single-component names, loadings, squared shares and displayed totals matched")
    check_selection(args, refs, signs[0])
    print("Component selection, permutations and annotation tests matched")
    check_experiments(args, refs)
    print("Position and ID subsets, aligned annotations, reductions and repeated primary fields matched")
    check_views(args, refs)
    print("Mixed sparse and delayed assays matched after selection and joins")
    check_matrix(args, refs)
    print("46 dense and 46 delayed summaries, subsets and two block directions matched")
    check_intervals(args, refs)
    print(f"{len(refs['intervals'])} interval comparisons and integer runs matched")


if __name__ == "__main__":
    main()

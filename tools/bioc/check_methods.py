#!/usr/bin/env python3
"""Compare Bioc method calls with public functions or fixture values, including role overrides."""

import argparse
from collections import Counter
from pathlib import Path
import re
import subprocess

from check_guide import GUIDE, MARK, MODULES

MATRICES = """
use std::bioc::*
use std::bioc::matrix::*
use std::bioc::delayed::*
use std::bioc::sparse::*
use std::stats::*
use std::stats::weights::*
my xs = [[1.0,0.0,3.0,4.0],[0.0,6.0,3.0,0.0],[2.0,8.0,1.0,5.0]]
my a = assay_array xs
my d = delayed_array a
my m = sparsify_array a
"""

EXPERIMENTS = """
use std::bioc::views::*
my features = [["id"],["x"],["y"],["z"]]
my sites = [["site"],["a"],["b"],["c"],["d"]]
my e = experiment features sites xs
my v = source_experiment features sites m
my extra = experiment [["id"],["w"]] sites [[4.0,3.0,2.0,1.0]]
my next = experiment features [["site"],["f"]] [[4.0],[1.0],[9.0]]
"""


def declarations():
    counts = Counter()
    for path in MODULES:
        module = "graphics" if path.parent.name == "mark" else path.stem
        # Count concrete definitions, not the MatrixSource signatures.
        for name in re.findall(r"^[ \t]+pub \w+\.(\w+)[^\n]* =", path.read_text("utf-8"), re.M):
            counts[module, name] += 1
    return counts


def cases():
    def check(module, call, reference=None, suffix="", handler=""):
        method, _, args = call.partition(" ")
        receiver, name = method.split(".")
        if reference is None:
            reference = f"{name} {args} {receiver}" if args else f"{name} {receiver}"
        checks.append(((module, name), f"({handler}{call}){suffix}", f"({handler}{reference}){suffix}"))

    checks = []
    for call in ("record.fastq_id", "record.fastq_phred33", "record.fastq_phred64",
                 "record.format_fastq", "reads.read_fastq", "reads.fold_fastq 0 size",
                 "reads.fold_fastq_blocks 1 0 count", "reads.fold_fastq_pairs 0 bases"):
        check("fastq", call)
    check("fastq", "reads.print_fastq", handler="discard: ")
    check("fastq", "left.fold_fastq_mates right 0 bases", "fold_fastq_mates 0 bases left right")
    check("fastq", "left.print_fastq_mates right", "print_fastq_mates left right", handler="discard: ")
    yield "fastq", r"""
use std::bioc::fastq::*
my reads = fastq_text "@a/1 note\nNN\n+a/1\n@I\n@a/2\nT\n+\n!"
my left = fastq_text "@a/1 note\nNN\n+a/1\n@I\n"
my right = fastq_text "@a/2\nT\n+\n!"
my record = reads.read_fastq[0]
my size n i r = n+r.sequence.len
my count n i rs = n+builtin::length rs
my bases n i (p:fastq_pair) = n+p.first.sequence.len+p.second.sequence.len
my discard (x:[out] _) = catch x:
    out::write line, k -> discard: k ()
""", checks

    checks = []
    for call in ("row.mapped_pair", "data.fold_pairs 0 count", "data.read_pairs"):
        check("pairs", call)
    check("pairs", "data.print_pairs", handler="discard: ")
    yield "pairs", r"""
use std::bioc::pairs::*
my head = "## pairs format v1.0\n#chromsize: a 10\n"
my fields = "#columns: readID chr1 pos1 chr2 pos2 strand1 strand2\n"
my data = pairs_text (head+fields+"id\ta\t1\ta\t7\t+\t-\n")
my row = data.read_pairs.records[0]
my count n i r = n+r.pos1
my discard (x:[out] _) = catch x:
    out::write line, k -> discard: k ()
""", checks

    checks = []
    for call in ("file.h5_row_ids 0 2", "file.h5_col_ids 0 3", "file.read_h5_rows 0 2",
                 "file.read_h5_cols 0 3", "file.read_h5_block 0 2 0 3",
                 "file.fold_h5_blocks 2 0 count", "file.fold_h5_col_blocks 3 0 count",
                 "file.fold_h5_tiles 2 3 0 cells", "file.write_h5_block 0 0 slab",
                 "file.write_h5_rows 0 slab", "file.write_h5_cols 0 slab",
                 "file.save_h5", "file.close_h5"):
        check("hdf5", call, handler="mock: ")
    check("hdf5", "slab.h5_masked", suffix=".row_nobs")
    check("hdf5", "full.h5_complete", suffix=".row_sums")
    yield "hdf5", """
use std::bioc::hdf5::*
use std::bioc::delayed::*
use std::bioc::missing::*
my mock (x:[hdf5] _) = catch x:
    hdf5::row_ids (id,i,j), k -> k ["a","b"]
    hdf5::col_ids (id,i,j), k -> k ["x","y","z"]
    hdf5::read (id,i,b,j,d), k -> k ([2.0,0.0,4.0,0.0,6.0,8.0],[1],[3])
    hdf5::write (id,i,b,j,d,v,na,nan), k -> k ()
    hdf5::save id, k -> k ()
    hdf5::close id, k -> k ()
my file = h5_table {id:3,rows:2,cols:3}
my slab = mock: file.read_h5_rows 0 2
my count n i block = n+block.rows
my cells n i j block = n+block.rows*block.cols
my full = h5_from_source [[2.0,4.0],[5.0,6.0]]
""", checks

    checks = []
    check("pcatools_hdf5", "file.pca_h5", "pca_h5(file)", suffix=".variance", handler="mock: ")
    check("pcatools_hdf5", "file.random_h5_pca 1", "random_h5_pca(1,file)", suffix=".variance", handler="mock: ")
    check("pcatools_hdf5", "fit.project_h5 file", suffix=".rotated", handler="mock: ")
    yield "pcatools_hdf5", r"""
use std::bioc::hdf5::*
use std::bioc::pcatools_hdf5::*
my mock (x:[hdf5] _) = catch x:
    hdf5::row_ids (id,i,j), k -> mock (k ["a","b","c"])
    hdf5::col_ids (id,i,j), k -> mock (k ["x","y","z","w","t"])
    hdf5::read (id,i,stop,j,end), k ->
        my a = [[1.0,2.0,3.0,4.0,5.0],[1.0,2.0,2.0,1.0,9.0],[2.0,-2.0,0.0,0.0,1.0]]
        my row = (j..<end).map: \p -> a[i][p]
        mock (k (row,[],[]))
    v -> v
my file = h5_table {id:1,rows:3,cols:5}
my fit = mock: pca_h5(rank=just 2,block_size=2,file)
""", checks

    checks = []
    for module, source in [("matrix", "a"), ("delayed", "d"), ("sparse", "m")]:
        for axis, weights in [("row", "[1.0,3.0,0.0,4.0]"), ("col", "[4.0,1.0,3.0]")]:
            check(module, f"{source}.summarize_{axis}s sum", f"summarize_{axis}s sum a")
            reducers = "sums means vars sds medians mins maxs ranges iqrs mads ranks log_sum_exps"
            calls = [*reducers.split(), "quantiles [0.25,0.75]", f"weighted_means {weights}", "counts 0.0"]
            counts = "[1,3,0,4]" if axis == "row" else "[4,1,3]"
            picks = "[3,0,2]" if axis == "row" else "[2,0,1,2]"
            calls += ["any 0.0", "all 0.0", "order_stats 1", "collapse " + picks]
            calls += [f"weighted_{stat} {weights}" for stat in
                      ("vars", "sds", "pvars", "psds", "medians", "mads", "medians_r", "mads_r")]
            calls += [f"frequency_{stat} {counts}" for stat in ("vars", "sds", "medians", "mads")]
            calls.append(f"weighted_medians_with tie_min {weights}")
            for reducer in calls:
                call = f"{axis}_{reducer}"
                ref = f"sparse_{call} m" if source == "m" else f"{call} a"
                check(module, f"{source}.{call}", ref)
    yield "summaries", MATRICES, checks

    checks = []
    for axis in ("row", "col"):
        for op in ("cumsums", "cumprods", "cummins", "cummaxs", "prods", "diffs 1",
                   "sd_diffs 1", "var_diffs 1", "mad_diffs 1", "iqr_diffs 1",
                   "tabulates [0.0,3.0]", "set_means [[2,1],[0]]", "set_sums [[2,1],[0]]"):
            check("series", f"a.{axis}_{op}")
        check("series", f"m.sparse_{axis}_diffs 1", suffix=".realize")
    yield "series", MATRICES + "use std::bioc::series::*\n", checks

    checks = []
    setup = MATRICES + """
use std::bioc::missing::*
use std::bioc::masked_files::*
use std::stats::table::*
use std::stats::missing::*
my table = [["a","b"],["1",""],["NA","0"]]
my nums = numeric_columns_at [0,1] table
my mask = sparse_matrix 3 4 [0,1] [1,0] [2.0,-3.0]
my flags = [[true,false,true,true],[false,true,true,true],[true,true,true,true]]
my x = m.with_missing [0,1] [1,0]
my join a s = a+s
my rows = ["r1","r2","r3"]
my cols = ["x","y","z","w"]
"""
    for op in ("a.with_presence flags", "d.with_missing [0,1] [1,0]", "m.with_missing_pattern mask",
               "x.masked_subset [2,0,0] [1,2]", "x.masked_transpose"):
        check("missing", op, suffix=".row_missing_counts")
    check("missing", "x.missing_at 0 1")
    check("missing", "x.as_numeric_columns")
    check("missing", "table.masked_table_at [1,0]", suffix=".as_numeric_columns")
    check("missing", "nums.masked_columns", suffix=".as_numeric_columns")
    for axis in ("row", "col"):
        for op in ("missing_counts", "any_missing", "nobs", "estimates 2 mean"):
            check("missing", f"x.{axis}_{op}")
        for op in ("mean", "var", "sd", "median", "mad"):
            check("missing", f"x.{axis}_{op}_estimates")
        check("missing", f"x.complete_{axis}_indices")
        check("missing", f"x.summarize_observed_{axis}s sum")
        for op in ("sums", "means", "vars", "sds", "mins", "maxs", "medians", "iqrs", "mads",
                   "quantiles [0.25,0.75]", "counts 0.0", "any 0.0", "all 0.0",
                   "tabulates [0.0,2.0,0.0]", "prods", "log_sum_exps", "ranges", "order_stats 1"):
            check("missing", f"x.{axis}_observed_{op}")
        check("missing", f"x.{axis}_observed_ranks", suffix=".as_numeric_columns")
        weights = "[1,3,0,4]" if axis == "row" else "[4,1,3]"
        for op in ("means", "vars", "sds", "pvars", "psds", "medians", "mads", "medians_r", "mads_r"):
            check("missing", f"x.{axis}_observed_weighted_{op} {weights}")
        for op in ("vars", "sds", "medians", "mads"):
            check("missing", f"x.{axis}_observed_frequency_{op} {weights}")
        check("missing", f"x.{axis}_observed_weighted_medians_with tie_max {weights}")
    for op in ("fill_masked 3.0", "fill_masked_rows [1,2,3]", "fill_masked_cols [3,1,4,2]"):
        check("missing", f"x.{op}", suffix=".realize")
    for kind in ("csv", "tsv"):
        check("masked_files", f'x.fold_masked_{kind}_chunks 2 "" join rows cols')
    yield "missing", setup, checks

    checks = []
    setup = MATRICES + """
use std::bioc::exchange::*
use std::bioc::matrix_market::*
my rows = ["x","y","z"]
my cols = ["a","b","c","d"]
my keep chunks text = chunks+[text]
"""
    check("matrix_market", "m.matrix_market")
    check("matrix_market", "m.fold_mtx_chunks 3 [] keep")
    check("exchange", "d.fold_csv_chunks 2 [] keep rows cols")
    check("exchange", "m.fold_tsv_chunks 1 [] keep rows cols")
    yield "exchange", setup, checks

    checks = []
    setup = MATRICES + """
struct custom {values:array (array float)} with:
    impl MatrixSource:
        pub x.matrix_rows = 3
        pub x.matrix_cols = 4
        pub x.matrix_value ij = x.values[ij[0]][ij[1]]
my c = custom {values:a}
my inc x = x+1.0
my diff x y = x-y
my part i rows = (i,rows.row_sums)
my collect state i rows = state+[part i rows]
"""
    check("delayed", "c.as_delayed", "d", ".realize")
    check("delayed", "c.matrix_region 1 2 2 2", "matrix_block [1,2] [2,3] d")
    check("delayed", "d.as_delayed", "d", ".realize")
    check("sparse", "m.as_delayed", "d", ".realize")
    check("sparse", "m.delayed_sparse", "d", ".realize")
    for module, source in [("delayed", "d"), ("sparse", "m")]:
        check(module, f"{source}.matrix_rows", "3")
        check(module, f"{source}.matrix_cols", "4")
        check(module, f"{source}.matrix_value [1,2]", "3.0")
        check(module, f"{source}.block [1,2] [3,1]", "matrix_block [1,2] [3,1] d")
        check(module, f"{source}.realize", "xs")
        for axis in ["row", "col"]:
            check(module, f"{source}.map_{axis}_blocks 2 part")
            check(module, f"{source}.fold_{axis}_blocks 2 [] collect")
    check("delayed", "d.delayed_map inc", suffix=".realize")
    check("delayed", "d.delayed_zip diff (d.delayed_map inc)",
          "delayed_zip diff d (delayed_map inc d)", ".realize")
    for name in ["delayed_cbind", "delayed_rbind"]:
        check("delayed", f"d.{name} (d.delayed_map inc)", f"{name} d (delayed_map inc d)", ".realize")
    check("delayed", "d.delayed_transpose", suffix=".realize")
    check("delayed", "d.delayed_subset [2,0] [1]", suffix=".realize")
    yield "readers", setup, checks

    checks = []
    for name in ["nonempty_rows", "nonempty_cols", "compact_sparse"]:
        check("compact", f"m.{name}")
    for call in ["nnzero", "sparse_entries", "sparse_value 1 2", "sparse_take_rows [2,1]",
                 "sparse_take_cols [3,1]", "sparse_subset [1] [1,2]", "sparse_transpose"]:
        check("sparse", f"m.{call}")
    for name in ["row_nonzeros", "col_nonzeros", "matvec ws", "crossprod vs"]:
        check("sparse", f"m.{name}", f"sparse_{name} m")
    check("sparse", "m.show", '"compressed_matrix(3 x 4, nnz=9)"')
    check("sparse", "m.sparse_product mt", "sparse_product m mt")
    for name in ["sparse_cbind", "sparse_rbind", "sparse_add"]:
        check("sparse", f"m.{name} other", f"{name} m other")
    setup = MATRICES + """
use std::bioc::compact::*
use std::bioc::scaled::*
use std::bioc::products::*
my mt = sparse_transpose m
my other = sparse_matrix 3 4 [1] [2] [8.0]
my ws = [1.0,2.0,3.0,4.0]
my vs = [3.0,1.0,7.0]
my t = column_scale [1.0,2.0,3.0,4.0] [4.0,2.0,3.0,1.0]
my op = column_products t m
my z = apply_columns t m
"""
    check("scaled", "t.centers", "ws")
    check("scaled", "t.apply_columns m", "z", ".realize")
    check("scaled", "t.restore_columns z", "restore_columns t z", ".realize")
    check("products", "m.column_products t", "op", ".matvec ws")
    check("products", "op.matvec ws", "operator_matvec ws op")
    check("products", "op.crossprod vs", "operator_crossprod vs op")
    yield "sparse", setup, checks

    checks = []
    for module, src in [("bioc", "e"), ("views", "v")]:
        check(module, f"{src}.as_experiment", "e")
        check(module, f"{src}.feature_annotations", "features")
        check(module, f"{src}.sample_annotations", "sites")
        for call in ["row_ids", "col_ids", "experiment_size", "assay_array_at 0"]:
            check(module, f"{src}.{call}")
        for call in ["with_row_data features", "with_col_data sites", "add_assay xs",
                     "with_assay_at 0 xs", "select_assays [0]", "subset_experiment [1,0] [3,1]",
                     "take_features [1]", "take_samples [2,0]",
                     "align_features fids", "align_samples sids"]:
            name, args = call.split(" ", 1)
            check(module, f"{src}.{call}", f"{name} {args} e", ".as_experiment")
        for name, arg in [("combine_features", "extra"), ("combine_samples", "next")]:
            right = arg if src == "e" else f"{arg}.as_view"
            check(module, f"{src}.{name} {right}", f"{name} e {arg}", ".as_experiment")
        check("views", f"{src}.as_view", "v", ".as_experiment")
        check("views", f"{src}.add_source m", "add_source m v", ".as_experiment")
    check("bioc", "e.assay_at 0")
    check("bioc", "e.select_feature_ids [\"z\",\"x\"]", "e.take_features [2,0]")
    check("bioc", "e.select_sample_ids [\"d\"]", "e.take_samples [3]")
    check("bioc", "v.subset_ids [\"z\"] [\"b\",\"d\"]", "e.subset_experiment [2] [1,3]",
          ".as_experiment")
    check("bioc", "e.annotate_features units", "experiment merged sites xs")
    check("bioc", "v.annotate_samples zones", "experiment features grouped xs", ".as_experiment")
    check("bioc", "labeled.feature_groups_at 1", '{indices:[[0,2],[1]],levels:["m","s"]}')
    check("bioc", "labeled.sample_groups_at 1", '{indices:[[0,1,3],[2]],levels:["A","B"]}')
    check("delayed", "e.delayed_assay 0", "delayed_assay 0 e", ".realize")
    check("views", "v.delayed_assay 0", "delayed_assay 0 e", ".realize")
    check("views", "v.with_source_at 0 d", suffix=".as_experiment")
    for axis in ("samples", "features"):
        for op, arg in (("summarize", "1 median"), ("sum", "1"), ("mean", "1")):
            name = f"{op}_{axis}_by"
            check("views", f"labeled.{name} {arg}", f"{name} {arg} labeled.as_view", ".as_experiment")
    yield "annotations", MATRICES + EXPERIMENTS + """
my fids = ["y","z","x"]
my sids = ["d","a","b","c"]
my units = [["k","unit"],["z","m"],["y","s"],["x","m"]]
my zones = [["k","area"],["d","A"],["a","A"],["b","A"],["c","B"]]
my merged = [["id","unit"],["x","m"],["y","s"],["z","m"]]
my grouped = [["site","area"],["a","A"],["b","A"],["c","B"],["d","A"]]
my labeled = experiment merged grouped xs
""", checks

    checks = []
    check("single_cell", "s.as_experiment", "e")
    for call, expected in [
        ("take_features [2,1]", "select_main_features [2,1] s"),
        ("take_samples [2]", "select_cells [2] s"),
        ("align_features [\"z\",\"x\",\"y\"]", "select_main_features [2,0,1] s"),
        ("align_samples [\"b\",\"a\",\"c\",\"d\"]", "select_cells [1,0,2,3] s"),
        ("subset_experiment [2] [3,0]", "subset_cells [2] [3,0] s"),
        ("with_col_data sites", "s"), ("with_row_data features", "s"),
        ("with_reduced_dim_at 0 fit.yvars fit.rotated", "s"), ("with_alt_exp_at 0 extra", "s"),
        ("select_reduced_dims []", "base.add_alt_exp extra"),
        ("select_alt_exps []", "base.add_pca fit"),
    ]:
        check("single_cell", f"s.{call}", expected)
    for call in ["reduced_dim_at 0", "alt_exp_at 0", "swap_alt_exp 0", "select_cells [2,1]",
                 "select_main_features [2,0]", "subset_cells [0] [2,3]"]:
        check("single_cell", f"s.{call}")
    for call in ["add_pca fit", "add_alt_exp extra", "add_reduced_dim fit.yvars fit.rotated"]:
        check("single_cell", f"base.{call}")
    yield "reductions", MATRICES + EXPERIMENTS + """
use std::bioc::single_cell::*
use std::bioc::pcatools::*
my base = single_cell e
my fit = assay_pca(rank=just 2,0,e)
my s = add_alt_exp extra (add_pca fit base)
""", checks

    checks = []
    for call in ["primary_ids", "experiment_at 1", "primary_data_at 0", "primary_groups_at 1",
                 "primary_counts", "complete_primaries", "replicated_primaries", "select_primaries [2,1]",
                 "select_experiments [1,0]", "intersect_columns", "annotated_experiment_at 0",
                 "merge_replicates", "merge_replicates_by maximum"]:
        check("multi_assay", f"m.{call}")
    check("multi_assay", 'm.select_primary_ids ["S","Q"]', "select_primaries [3,1] m")
    check("multi_assay", "m.with_primary_data sites", "m")
    check("multi_assay", 'm.annotate_primaries [["k"],["R"],["P"],["S"],["Q"]]', "m")
    setup = (GUIDE / "multi_assay.yu").read_text("utf-8").split("\nsay ", 1)[0]
    yield "multiple", setup, checks

    checks = []
    for call in ["range_ends", "take_ranges [2,0]", "shift_ranges 1", "reduce_ranges", "disjoin_ranges",
                 "gaps 1 15", "coverage", "coverage_window 1 15", "weighted_coverage 1 15 [1,3,4]"]:
        check("ranges", f"x.{call}")
    for name in ["range_union", "intersect_ranges", "setdiff_ranges", "find_overlaps",
                 "count_overlaps", "overlaps_any"]:
        check("ranges", f"x.{name} y", f"{name} x y")
    for call in ["run_id 2", "run_at 1", "window_runs 1 3", "decode_runs", "sum_runs"]:
        check("vectors", f"r.{call}")
    check("vectors", "h.query_counts", "count_overlaps x y")
    check("vectors", "h.subject_counts", "count_overlaps y x")
    # The fixture has the same traversal order from both sides.
    check("vectors", "h.reverse_hits", "find_overlaps y x")
    yield "ranges", """
use std::bioc::ranges::*
use std::bioc::vectors::*
my x = iranges [1,5,10] [3,2,4]
my y = iranges [2,9,13,15] [4,3,1,2]
my h = find_overlaps x y
my r = rle [3,3,5,1,1,0]
""", checks

    checks = []
    for call in ["v.run_id 3", "names.run_at 1", "mask.window_runs 1 3",
                 "v.decode_runs", "v.sum_runs", "mask.sum_runs", "names.take_run_values [2,0,2]",
                 "v.mean_runs", "v.variance_runs", "v.sd_runs", "v.median_runs", "v.mad_runs",
                 "v.fold_runs [] pairs", "names.fold_run_pairs mask [] combine", "v.keep_runs mask"]:
        check("vectors", call)
    yield "runs", """
use std::bioc::vectors::*
my v = numeric_runs [3.5,1.0,3.5] [1,2,2]
my names = rle_labels ["x","x","y","x","x"]
my mask = logical_runs [true,false,true] [1,2,2]
my pairs a v n = a+[(v,n)]
my combine s v b n = s+[(v,b,n)]
""", checks

    checks = []
    for name in ["run_svd", "singular_values", "run_pca"]:
        check("singular", f"m.{name}", f"{name}(m)")
    check("singular", "svd.reconstruct", "reconstruct_svd svd")
    check("singular", "p.predict_rows d", "project_pca_rows p d")
    for name in ["run_random_svd", "random_singular_values", "run_random_pca"]:
        check("randomized", f"large.{name} 2", f"{name}(2,large)")
    yield "decompositions", MATRICES + """
use std::bioc::singular::*
use std::bioc::randomized::*
my svd = run_svd(m)
my p = run_pca(m)
my large = sparse_matrix 9 8 [0,1,2,4,6,8] [1,2,3,5,6,7] [9.0,7.0,4.0,3.0,2.0,1.0]
""", checks

    checks = []
    check("pcatools", "xs.pca_tools", "pca_tools(xs)")
    check("pcatools", "m.pca_source", "pca_source(m)")
    check("pcatools", "e.assay_pca 0", "assay_pca(0,e)")
    check("pcatools", "m.random_pca_source 1", "random_pca_source(1,m)")
    check("pcatools", "e.random_assay_pca 1 0", "random_assay_pca(1,0,e)")
    yield "pca_inputs", MATRICES + EXPERIMENTS + "\nuse std::bioc::pcatools::*\n", checks

    checks = []
    for call in ["get_components [1,0]", "get_vars [1,0]", "get_loadings [1,0]", "get_scores [1,0]",
                 "project_assay 0 e", "project_source e.row_ids src", "cumulative_variance", "scree_data",
                 "components_for_variance 80.0", "loading_profile [2,0] 4",
                 "choose_marchenko_pastur 0.1", "choose_gavish_donoho 0.1", "top_loadings 1 3",
                 "eigencor [0,1] [2,3]", "eigencor_by spearman_test benjamini_hochberg [1] [2]",
                 "biplot_data 0 1 3", "pairs_data [0,2]"]:
        check("pcatools", f"fit.{call}")
    check("pcatools", "fit.reconstruct", "reconstruct_pca fit")
    check("pcatools", "fit.show", '"pca_result(samples=8, kept=7, components=7)"')
    check("pcatools", "fit.eigenvalues", "fit.sdev.map (\\x -> x*x)")
    check("pcatools", "fit.elbow", "find_elbow_point fit.variance")
    check("pcatools", "corr.estimate 0 0", "just corr.estimates[0][0]")
    setup = MARK.read_text("utf-8").split("\nmy scree =", 1)[0]
    yield "pca_results", setup + """
use std::stats::infer::*
use std::stats::adjust::*
use std::bioc::sparse::*
my src = sparsify rows
my corr = eigencor [0,1] [2,3] fit
""", checks

    checks = []
    for call in ["screeplot", "screeplot_marked 2", "plot_loadings 0 4", "biplot 0 1 3",
                 "loading_map [0,1,2] 5", "contribution_plot [0,1,2] 4",
                 "biplot_by 1 0 1 3", "biplot_encircled 1 0 1 3", "biplot_shaped 1 2 1 0 2",
                 "biplot_layer layer 1 (just 2) 0 1 2",
                 "pairsplot [0,1,2]", "pairsplot_by 1 [2,0,1]", "pairsplot_shaped 1 2 [1,0]",
                 "eigencorplot [0,1] [2,3]", "eigencorplot_by spearman_test benjamini_hochberg [1] [2]"]:
        check("graphics", f"fit.{call}")
    check("graphics", "layer.encircle_controls size points")
    check("graphics", "layer.encircle_path size points")
    yield "figures", setup + """
use std::stats::infer::*
use std::stats::adjust::*
use std::mark::drawing::*
my layer = geom_encircle(s_shape=1.0)
my size = pt 400 200
my points = [pt 100 60,pt 120 65,pt 100 90]
""", checks

    checks = []
    for constructor in ("a.build_index", "d.build_index_by manhattan", "m.cosine_index",
                        "m.kd_index", "d.cosine_kd_index"):
        check("neighbors", constructor, suffix=".find_distance 2")
    for call in ["a.find_knn 2", "d.find_knn_at 1 [1,0]", "idx.query_knn 2 q",
                 "idx.find_neighbors 6.0", "m.query_neighbors 4.0 q"]:
        check("neighbors", call, suffix=".index")
    for call in ["m.find_distance 2", "idx.query_distance 1 q",
                 "idx.count_neighbors 3.0", "d.count_query_neighbors 5.0 q"]:
        check("neighbors", call)
    check("neighbors", "idx.find_mutual_nn 2 1 q")
    check("neighbors", "idx.find_neighbors_each [5.0,0.0,9.0]", suffix=".index")
    check("neighbors", "idx.query_neighbors_each [4.0,8.0] q", suffix=".distance")
    check("neighbors", "a.count_neighbors_each [3.0,0.0,9.0]")
    check("neighbors", "d.count_query_neighbors_each [4.0,8.0] q")
    check("neighbors", "neighbors.neighbor_hits", suffix=".subject_counts")
    yield "neighbors", MATRICES + """
use std::bioc::neighbors::*
use std::stats::distance::*
my idx = a.build_index_by manhattan
my q = [[3.0,0.0,2.0,4.0],[1.0,6.0,2.0,9.0]]
my neighbors = idx.query_knn 2 q
""", checks

    checks = []
    for call in ["a.make_knn_graph 2", "a.make_directed_knn_graph 1",
                 "idx.make_snn_graph_by snn_jaccard 2", "idx.make_snn_graph 1",
                 "ids.knn_graph", "ids.directed_knn_graph", "ids.snn_graph",
                 "ids.snn_graph_by snn_number"]:
        check("graphs", call, suffix=".realize")
    yield "graphs", MATRICES + """
use std::bioc::graphs::*
use std::bioc::neighbors::*
my idx = m.build_index
my ids = (d.find_knn 1).index
""", checks

    checks = []
    for call in ["g.weak_components", "g.modularity labels", "g.modularity_at 0.5 labels",
                 "g.merge_communities 2 labels", "g.merge_communities_at 0.5 2 labels",
                 "fit.community_table ids"]:
        check("communities", call)
    check("communities", "g.cluster_graph labels", suffix=".realize")
    check("communities", "g.louvain", suffix=".membership")
    check("communities", "g.louvain_at 0.5", suffix=".scores")
    check("communities", "g.louvain_sweep [1.0,2.0]", suffix="[1].sizes")
    check("communities", "fit.show", '"community_result(vertices=4, groups=2, score=0.5)"')
    yield "communities", """
use std::bioc::communities::*
use std::bioc::graphs::*
use std::bioc::sparse::*
my g = knn_graph [[1],[0],[3],[2]]
my labels = [7,-2,4,4]
my ids = ["x","y","z","w"]
my fit = g.louvain
""", checks

    checks = []
    for call, suffix in [
        ("x.embedding_quality 2 y", ".local_continuity"), ("x.embedding_quality_at 1 ids y", ".shared"),
        ("x.embedding_sweep ks y", "[1].omissions"), ("x.embedding_sweep_at ks ids y", "[0].ids"),
        ("d.embedding_quality_distances 2 e", ".local_trustworthiness"),
        ("d.embedding_quality_distances_at 2 ids e", ".retention"),
        ("d.embedding_sweep_distances ks e", "[0].intrusions"),
        ("d.embedding_sweep_distances_at ks ids e", "[1].lcmc"),
        ("x.trustworthiness 1 y", ""), ("x.continuity 1 y", ""),
        ("x.neighborhood_changes 2 1 y", ".kept[0].id"),
        ("d.neighborhood_changes_distances 3 1 e", ".center"),
        ("x.neighborhood_bounds 2 0.0 0 y", ".original.tied"),
        ("d.neighborhood_bounds_distances 3 0.1 1 e", ".max_shared"),
        ("x.retention_bounds ks 0.0 y", "[0].expected_retention"),
        ("x.retention_bounds_at ks 0.1 ids y", "[1].lower"),
        ("d.retention_bounds_distances ks 0.0 e", "[1].min_shared"),
        ("d.retention_bounds_distances_at ks 0.05 ids e", "[0].upper"),
        ("a.neighbor_overlap b", ".jaccard"),
        ("d.find_knn_distances 2", ".index"),
    ]:
        check("manifold", call, suffix=suffix)
    yield "manifold", """
use std::bioc::manifold::*
use std::bioc::neighbors::*
use std::stats::distance::*
my x = [[0.0,1.0],[0.4,3.0],[0.9,4.0],[2.0,0.0],[0.0,1.0],[2.5,4.0]]
my y = [[1.0],[0.0],[2.0],[4.0],[5.0],[6.0]]
my d = with_metric manhattan x
my e = with_metric euclidean y
my a = x.find_knn 1
my b = y.find_knn 2
my ids = [0,4,1,0]
my ks = [2,1]
""", checks

    checks = []
    for call, suffix in [
        ("x.procrustes target", ".rmse"),
        ("x.procrustes_at [0,1,2] target", ".coordinates"),
        ("x.weighted_procrustes w target", ".scale"),
        ("x.rigid_procrustes target", ".residuals"),
        ("x.weighted_rigid_procrustes w target", ".rotation"),
        ("x.procrustes_correlation target", ""),
        ("x.procrustes_permutations orders target", ".p_value"),
        ("x.procrustes_test 17 5 target", ".permutations"),
        ("f.apply_procrustes [[1.0,2.0]]", ""),
    ]:
        check("procrustes", call, suffix=suffix)
    check("procrustes", "f.show", '"procrustes_fit(points=5, dimensions=2)"')
    yield "procrustes", """
use std::bioc::procrustes::*
my x = [[0.0,0],[1.0,0],[0.0,1],[1.0,1],[2.0,2]]
my target = [[10.0,18],[10.0,20],[12.0,18],[12.0,20],[19.0,22]]
my orders = [[0,1,2,3,4],[0,2,1,3,4],[3,0,1,2,4],[4,3,2,1,0]]
my w = [1.0,3,2,1,0]
my f = x.procrustes target
""", checks

    checks = []
    for call, suffix in [
        ("t.geodesic_components", ".membership"), ("t.geodesic_path 3 0", ""),
        ("t.geodesic_distances", ""), ("t.geodesic_distances_at [3,0]", ""),
        ("x.isomap 2 2", ".coordinates"), ("d.isomap_distances 2 2", ".cover.landmarks"),
        ("t.isomap_neighbors 2", ".axes.eigenvalues"), ("x.landmark_isomap 2 ids 2", ".geodesics"),
        ("t.landmark_isomap_neighbors ids 2", ".coordinates"),
        ("x.farthest_isomap 2 0 4 2", ".cover.radii"),
        ("t.farthest_isomap_neighbors 0 4 2", ".cover.landmarks"),
        ("f.isomap_distances_to links", ""), ("f.project_isomap_neighbors links", ""),
        ("f.project_isomap 2 query x", ""),
    ]:
        check("isomap", call, suffix=suffix)
    check("isomap", "f.show", '"isomap_fit(points=5, landmarks=3, axes=2)"')
    yield "isomap", """
use std::bioc::isomap::*
use std::bioc::neighbors::*
use std::stats::distance::*
my x = [[0.0,1.0],[0.4,1.2],[1.0,1.0],[2.0,1.0],[2.0,0.0]]
my d = with_metric euclidean x
my t = x.find_knn 2
my ids = [0,1,2]
my query = [[0.0,1.0],[2.0,0.5]]
my links = x.query_knn 2 query
my f = t.landmark_isomap_neighbors ids 2
""", checks

    checks = []
    for call, suffix in [
        ("r.perplexity_weights 1.5", ".weights"), ("x.tsne_probabilities 2", ".joint"),
        ("d.tsne_probabilities_distances 2.5", ".bandwidths"),
        ("y.student_probabilities", ""), ("x.tsne 43 2 2 3", ".coordinates"),
        ("d.tsne_distances 61 2.5 1 5", ".contributions"), ("p.tsne_matrix", ""),
        ("p.tsne_objective y", ".gradient"), ("p.tsne_from plan 3 y", ".velocity"),
        ("p.tsne_seeded plan 11 3 4", ".coordinates"), ("p.fit_tsne 13 2 3", ".cost"),
        ("f.resume_tsne 2", ".gains"),
    ]:
        check("tsne", call, suffix=suffix)
    check("tsne", "p.show", '"tsne_affinities(points=5, perplexity=2.5)"')
    check("tsne", "f.show", '"tsne_fit(points=5, axes=2, iterations=1)"')
    yield "tsne", """
use std::bioc::tsne::*
use std::stats::distance::*
my r = [1.0,2.0,3.0]
my x = [[0.0],[1.0],[2.0],[3.0],[4.0]]
my d = with_metric euclidean x
my y = [[0.0,0.0],[0.0,0.2],[0.2,-0.1],[-0.5,-0.4],[1.0,0.1]]
my p = x.tsne_probabilities 2.5
my plan = tsne_options(learning_rate=0.5,2)
my f = p.tsne_from plan 1 y
""", checks

    checks = []
    for call, suffix in [
        ("y.barnes_hut_forces 0.4", ".repulsion"), ("x.bh_probabilities 2 3", ".joint.values"),
        ("t.bh_probabilities_neighbors 2.1", ".effective"),
        ("x.bh_tsne 7 2 3 0.5 4", ".coordinates"),
        ("t.bh_tsne_neighbors 7 2 0.5 4", ".terms"),
        ("p.bh_tsne_objective 0.5 y", ".gradient"), ("p.bh_tsne_from plan 0.5 3 y", ".coordinates"),
        ("p.bh_tsne_seeded plan 0.5 7 3", ".velocity"), ("p.fit_bh_tsne 17 0.0 2", ".estimated_cost"),
        ("f.resume_bh_tsne 3", ".coordinates"),
    ]:
        check("barnes_hut", call, suffix=suffix)
    check("barnes_hut", "p.show", '"bh_affinities(points=5, neighbors=3)"')
    check("barnes_hut", "f.show", '"bh_tsne_fit(points=5, iterations=2)"')
    yield "barnes_hut", """
use std::bioc::barnes_hut::*
use std::bioc::tsne::*
use std::bioc::neighbors::*
my x = [[0.0],[1.0],[2.0],[3.0],[4.0]]
my y = [[0.0,0.0],[0.0,0.2],[0.2,-0.1],[-0.5,-0.4],[1.0,0.1]]
my t = x.find_knn 3
my p = t.bh_probabilities_neighbors 2.0
my plan = tsne_options(learning_rate=0.5,2)
my f = p.bh_tsne_from plan 0.5 2 y
""", checks

    checks = []
    for call, suffix in [
        ("x.umap_graph 4", ".links.mass"), ("x.umap_graph_by 1.5 0.5 4", ".graph.values"),
        ("d.umap_graph_distances 4", ".links.sigma"), ("t.umap_graph_neighbors", ".links.rho"),
        ("t.umap_graph_neighbors_by 1 0", ".graph.row_index"),
        ("x.umap 37 4 2 3", ".coordinates"), ("d.umap_distances 37 4 1 2", ".draws"),
        ("g.umap_query_links links", ".weights"), ("g.umap_spectral 2", ".values"),
        ("g.umap_spectral_approx 17 3 2", ".residuals"),
        ("g.umap_from plan 37 2 x", ".coordinates"), ("g.umap_seeded plan 37 1 3", ".seed"),
        ("g.fit_umap 7 1 4", ".coordinates"), ("curve.umap_similarity 2.0", ""),
        ("f.umap_barycenters links", ""), ("f.project_umap_neighbors 43 2 links", ".coordinates"),
        ("f.project_umap 43 2 extra x", ".coordinates"),
    ]:
        check("umap", call, suffix=suffix)
    check("umap", "g.show", '"umap_network(points=8, neighbors=4)"')
    check("umap", "f.show", '"umap_fit(points=8, axes=2, epochs=2)"')
    yield "umap", """
use std::bioc::umap::*
use std::bioc::neighbors::*
use std::stats::distance::*
my x = [[1,0],[2,0.25],[3,-2],[4,3],[5,2],[6,1],[7,0.5],[8,0]]
my t = x.find_knn 3
my d = with_metric euclidean x
my extra = [[1.5,1.0],[4.0,1.0]]
my links = x.query_knn 4 extra
my g = x.umap_graph 4
my plan = umap_options(negative_sample_rate=2,0.4)
my curve = plan.curve
my f = g.umap_from plan 37 2 x
""", checks

    checks = []
    for call, suffix in [
        ("g.walk_probabilities 2 [0,2,0]", ".realize"), ("g.walktrap_merges 2", ".left"),
        ("g.walktrap", ".membership"), ("g.walktrap_steps 3", ".scores"),
        ("g.walktrap_at 0.2 1", ".score"), ("g.walktrap_sweep 2 [0.0,4.0]", "[1].sizes"),
        ("t.walktrap_cut 3", ""), ("t.best_walktrap 0.5", ".sizes"),
        ("x.knn_clusters 1", ".membership"), ("x.snn_clusters 1", ".membership"),
        ("x.snn_clusters_by snn_number 1", ".membership"),
    ]:
        check("walktrap", call, suffix=suffix)
    check("walktrap", "t.show", '"walktrap_tree(vertices=4, merges=2)"')
    check("walktrap", "f.show", '"walktrap_result(groups=2, steps=4)"')
    yield "walktrap", """
use std::bioc::graphs::*
use std::bioc::walktrap::*
use std::bioc::sparse::*
my x = [[0.0],[1.0],[4.0],[6.0]]
my g = x.make_knn_graph 1
my f = g.walktrap
my t = f.tree
""", checks

    clusters = """
use std::bioc::bluster::*
use std::bioc::graphs::*
use std::bioc::neighbors::*
use std::bioc::sparse::*
use std::stats::partitions::*
my x = [[0.0,1.0],[1.0,0.0],[2.0,1.5],[2.6,1.2],[3.0,3.0],[4.0,3.0]]
my m = sparsify x
my ids = ["a","b","c","d","e","f"]
my weights = [1.0,2,1,1,1,1]
my a = [2,2,2,-4,-4,-4]
my b = [0,0,1,1,2,2]
my partitions = [a,b]
my idx = x.kd_index
my g = idx.make_knn_graph 2
my s = idx.approx_silhouette a
my p = idx.neighbor_purity 2 a
"""
    checks = []
    for call in ["m.cluster_summary a", "x.cluster_rmsd a", "idx.cluster_sums_of_squares a",
                 "idx.approx_silhouette a", "s.mean_width", "idx.neighbor_purity 2 a",
                 "m.unweighted_purity 2 a", "x.neighbor_purity_with weights 2 a",
                 "x.radius_purity 2.5 a", "idx.radius_purity_with weights 2.5 a",
                 "g.pairwise_modularity a", "partitions.compare_clusterings",
                 "partitions.compare_clusterings_by rand_score"]:
        check("bluster", call)
    check("bluster", "s.cluster_quality p", "cluster_quality s p")
    check("bluster", "s.cluster_diagnostics ids p", "cluster_diagnostics ids s p")
    for op in ("pairwise_rand", "unadjusted_pairwise_rand", "nested_clusters"):
        check("bluster", f"a.{op} b", f"{op} a b")
    check("bluster", "a.link_clusters b", "link_clusters a b", ".weights.realize")
    check("bluster", "a.link_clusters_by link_larger b", "link_clusters_by link_larger a b",
          ".weights.realize")
    for op in ("sum", "mean"):
        check("bluster", f"m.sparse_{op}_samples [4,4]", suffix=".matrix.realize")
        check("bluster", f"m.sparse_{op}_features a", suffix=".matrix.realize")
    yield "cluster_diagnostics", clusters, checks

    checks = []
    check("stability", "x.cluster_sweep [1.0,2.5] divide")
    check("stability", "a.cluster_stability partitions", "cluster_stability a partitions")
    check("stability", "a.cluster_stability_by unadjusted_pairwise_rand mean partitions",
          "cluster_stability_by unadjusted_pairwise_rand mean a partitions")
    for call in ("m.resampled_stability draws a fit",
                 "idx.resampled_stability_by unadjusted_pairwise_rand mean draws a fit",
                 "x.bootstrap_stability 17 4 a fit",
                 "idx.bootstrap_stability_by unadjusted_pairwise_rand mean 17 4 a fit",
                 "x.bootstrap_agreement 17 4 a fit",
                 "m.bootstrap_agreement_by rand_score 17 4 a fit"):
        check("stability", call)
    yield "stability", clusters + r"""
use std::bioc::stability::*
use std::stats::*
my divide cut rows = rows.map: \row -> if row[0] < cut: 0 else: 1
my fit = divide 2.0
my draws = [[0,0,2,3,4,5],[5,3,2,1],[2,1,0]]
""", checks

    checks = []
    check("ensemble", "runs.link_clusterings", suffix=".counts.realize")
    check("ensemble", "runs.link_clusterings_by link_smaller", suffix=".weights.realize")
    check("ensemble", "links.cluster_votes labels")
    check("ensemble", "links.cluster_consensus", suffix=".labels")
    check("ensemble", "links.cluster_consensus_at 0.3", suffix=".counts")
    check("ensemble", "m.recluster_centers b split")
    check("ensemble", "x.two_step_clusters initial split")
    check("ensemble", "ordered.show", '"clustered_matrix(6 x 2)"')
    for call in ("x.cluster_matrix ids fields",
                 "m.cluster_matrix_by diana hclust_average ids fields",
                 "m.order_by_trees rows columns ids fields",
                 "x.order_rows_by_tree rows ids fields",
                 "m.order_cols_by_tree columns ids fields"):
        check("ensemble", call, suffix=".values.realize")
    yield "ensemble", clusters + r"""
use std::bioc::ensemble::*
use std::bioc::delayed::*
use std::stats::cluster::*
my runs = [a,b,a]
my links = runs.link_clusterings
my labels = [-2,1,-2,-2,1,-2,1]
my initial rows = b
my split centers = centers.map: \x -> if x[0] < 2.0: -2 else: 1
my fields = ["X","Y"]
my rows = diana x
my columns = hclust_average [[1.0],[2.0]]
my ordered = x.order_by_trees rows columns ids fields
""", checks

    checks = []
    for call in ("g.graph_plot x a", "fit.cluster_map 0 1 g a", "fit.cluster_map_at [0,3] 0 1 g a",
                 "s.silhouette_plot", "s.named_silhouette_plot ids", "s.separation_plot p",
                 "s.named_separation_plot ids p"):
        check("graphics", call)
    check("graphics", "a.cluster_flow b", "cluster_flow a b")
    yield "cluster_pictures", clusters + """
use std::mark::clusters::*
use std::bioc::pcatools::*
my fit = pca_tools(transposed=true,x)
""", checks

    checks = []
    for call in ("layout.pcoa_plot 0 1 a", 'layout.pcoa_plot_at [(0,"a")] 0 1 a',
                 "layout.pcoa_shepard ids space", "held.landmark_plot 0 1",
                 'held.landmark_plot_at [(1,"e")] 0 1', 'held.landmark_shepard ["d","e","f"]',
                 "gap.gap_plot", "gap.gap_plot_at 2",
                 "x.gap_reference_plot 31 0 1"):
        check("graphics", call)
    yield "ordination_pictures", clusters + """
use std::mark::clusters::*
use std::stats::distance::*
use std::stats::ordination::*
use std::stats::gap::*
my space = with_metric euclidean x
my layout = pcoa 2 space
my held = (landmark_pcoa [0,1,2] 2 space).validate_landmarks [3,4,5] space
my gap = gap_summary [1.0,0.0] [[1.1,0.6],[1.3,0.7]]
""", checks

    checks = []
    for call in (
        'x.map_comparison "X" "Y" labels y',
        'x.map_tracks "X" "Y" labels pairs y',
        'x.neighborhood_map "X" "Y" delta y',
        'x.neighborhood_map_at ids "X" "Y" delta y',
        'delta.rank_plot',
        'delta.rank_plot_at ids',
        'scores.preservation_plot',
        'scores.retention_comparison "X" "Y" strict',
        "matched.procrustes_plot 0 1",
        "matched.procrustes_plot_at ids 1 0",
    ):
        check("graphics", call)
    yield "manifold_pictures", """
use std::bioc::manifold::*
use std::bioc::procrustes::*
use std::mark::manifold::*
my x = [[0.0,0],[1.0,0],[2.0,0.5],[4.0,1],[9.0,1],[10.0,1.5],[11.0,2]]
my y = [[0.0,0],[1.0,0],[10.0,1.5],[4.0,1],[2.0,0.5],[9.0,1],[11.0,2]]
my labels = ["A","A","B","A","C","B","C"]
my ids = ["a","b","c","d","e","f","g"]
my pairs = [(0,1),(1,2),(3,4)]
my delta = x.neighborhood_changes 2 0 y
my scores = x.embedding_sweep [2,1,3] y
my strict = x.embedding_sweep [3,1,2] x
my matched = x.procrustes y
""", checks

    checks = []
    for call in ("tree.dendrogram", "tree.named_dendrogram ids", "tree.cut_dendrogram 2 ids",
                 "m.clustered_heatmap", "m.clustered_heatmap_at 2.0", "m.heatmap_values",
                 "m.heatmap_values_at 3.0"):
        check("graphics", call)
    yield "matrix_pictures", """
use std::mark::clusters::*
use std::bioc::ensemble::*
use std::stats::cluster::*
my x = [[1.0,-3.0],[0.0,4.0],[2.0,-4.0]]
my ids = ["P","Q","R"]
my tree = diana x
my m = x.order_rows_by_tree tree ids ["M","E"]
""", checks

    checks = []
    for call in ("x.kmeans_pp 418 2", "initial.start_minibatch", "x.update_minibatch state",
                 "m.minibatch_pass 3 state", "m.train_minibatches 17 3 2 state",
                 "x.minibatch_kmeans 582 3 2 2", "x.minibatch_kmeans_from 582 3 2 initial",
                 "x.predict_centers initial", "m.assign_centers initial"):
        check("minibatch", call)
    check("minibatch", "state.show", '"minibatch_state(2 centers, 0 steps)"')
    yield "minibatch", """
use std::bioc::minibatch::*
use std::bioc::sparse::*
my x = [[-2.0,1.0],[3.0,2.0],[0.0,-2.0],[4.0,1.0]]
my m = sparsify x
my initial = [x[0],x[1]]
my state = initial.start_minibatch
""", checks

    checks = []
    for call in ("x.affinity_similarities", "x.affinity_propagation", "x.affinity_quantile 0.6",
                 "x.affinity_at (-8.0)", "s.affinity_preference 0.3", "s.affinity_from prefs",
                 "s.affinity_with 0.75 12 220 prefs"):
        check("affinity", call)
    check("affinity", "a.show", '"affinity_result(21 iterations, converged=true)"')
    check("affinity", "fit.show", '"exemplar_partition(3 groups)"')
    yield "affinity", """
use std::bioc::affinity::*
my x = [[0.0],[1.0],[2.0],[4.0],[6.0],[8.0],[17.0]]
my s = x.affinity_similarities
my prefs = [-25.0,-25,-25,-25,-25,-25,-25]
my a = s.affinity_with 0.75 12 220 prefs
my fit = case a.fit:
    nil -> builtin::abort "expected three exemplars"
    just f -> f
""", checks

    checks = []
    for call in ("g.toroidal_grid", "g.som_positions", "g.som_distance 0 3", "g.som_distances",
                 "f.som_counts", "f.som_plane 1", "f.som_u_matrix", "x.batch_som g radii init",
                 "x.batch_som_by som_gaussian g radii init", "x.online_som g radii rates init",
                 "x.online_som_by som_gaussian g radii rates init", "x.seeded_som 43 g radii",
                 "init.project_som f"):
        check("som", call)
    check("som", "g.show", '"som_grid(2 x 2)"')
    check("som", "f.show", '"som_fit(2 x 2, epochs=2)"')
    for call in ("f.som_overview", "f.som_components 0 1 names",
                 "f.som_components_at 5.0 0 1 names"):
        check("graphics", call)
    yield "som", """
use std::bioc::som::*
use std::mark::clusters::*
my g = hexagonal_grid 2 2
my x = [[0.0,2],[2.0,3],[5.0,5],[6.0,4],[3.0,2],[1.0,4]]
my radii = [1.1,0.0]
my rates = [0.5,0.2]
my init = [x[0],x[1],x[2],x[3]]
my f = x.batch_som g radii init
my names = ["First","Second"]
""", checks

    checks = []
    for call in ("m.dmm_totals", "m.dmm_means"):
        check("dmm", call)
    for call, suffix in [
        ("x.dmm_start 4 2", ".alpha"), ("x.predict_dmm m", ".posterior"),
        ("x.score_dmm m", ".nle"), ("x.fit_dmm_from 1 1.0e-7 m", ".model.alpha"),
        ("x.fit_dmm_with 2 1.0e-6 4 2", ".posterior"), ("x.fit_dmm 4 1", ".scores.bic"),
        ("x.select_dmm_by criterion 4 [1]", ".converged"), ("x.select_dmm 4 [1]", ".groups"),
    ]:
        check("dmm", call, suffix=suffix)
    check("dmm", "m.show", '"dmm_model(2 groups)"')
    check("dmm", "fit.show", '"dmm_fit(iterations=1, converged=false)"')
    yield "dmm", """
use std::bioc::dmm::*
my x = [[5,0],[4,1],[0,5],[1,4]]
my m = count_mixture [1.0,1.0] [[3.0,1.0],[1.0,3.0]]
my fit = x.fit_dmm_from 1 1.0e-7 m
my criterion (s:dmm_criteria) = s.laplace
""", checks

    checks = []
    check("files", "train.fold_file_rows [] row")
    check("files", "train.fold_file_blocks 3 [] block")
    check("files", "keyed.fold_feature_rows 0 [] feature")
    check("masked_files", "train.read_masked_matrix", suffix=".matrix.as_numeric_columns")
    check("masked_files", "missing.read_masked_features 0", suffix=".matrix.as_numeric_columns")
    check("masked_files", "train.fold_masked_rows [] masks")
    check("masked_files", "missing.fold_masked_feature_rows 0 [] named_masks")
    check("masked_files", "train.fold_masked_blocks 3 [] sizes")
    check("masked_files", "missing.fold_masked_feature_blocks 0 2 [] named_sizes")
    check("file_pca", "train.file_singular_values", "file_singular_values(train)")
    check("file_pca", "train.fit_file_pca", "fit_file_pca(train)")
    check("file_pca", "model.predict_rows src", "predict_file_pca model src")
    check("file_pca", "model.fold_score_blocks 2 [] block held")
    check("pcatools_file", "keyed.pca_feature_file", "pca_feature_file(keyed)")
    check("pcatools_file", "keyed.random_feature_pca 2", "random_feature_pca(2,keyed)")
    check("pcatools_file", "fit.project_feature_file future", "project_feature_file(future,fit)")
    yield "files", """
use std::bioc::files::*
use std::bioc::masked_files::*
use std::bioc::missing::*
use std::bioc::file_pca::*
use std::bioc::pcatools_file::*
use std::bioc::sparse::*
my path name = std::text::path::of_bytes: std::text::str::to_bytes ("examples/bioc/files/"+name)
my train = csv_matrix(columns=just [1,2],path "readings.csv")
my held = tsv_matrix(path "next.tsv")
my keyed = csv_matrix(path "channels.csv")
my missing = csv_matrix(path "gaps.csv")
my masks a i r = a+[(i,r.present)]
my named_masks a i id r = a+[(i,id,r.present)]
my sizes a i b = a+[(i,b.row_nobs)]
my named_sizes a i ids b = a+[(i,ids,b.row_nobs)]
my future = tsv_matrix(path "held_out.tsv")
my model = fit_file_pca(train)
my fit = pca_feature_file(remove_var=just 0.2,keyed)
my src = sparsify [[10.0,2.0],[12.0,3.0]]
my row s i xs = s+[(i,xs)]
my block s i xs = s+[(i,xs)]
my feature s i id xs = s+[(i,id,xs)]
""", checks


def verify(cli, write_yu=None):
    tested = Counter()
    for group, setup, checks in cases():
        for start in range(0, len(checks), 16):
            batch = checks[start : start + 16]
            name = f"{group}_{start:02}"
            # A record gives the same structural rendering to arrays, nested
            # experiment tables and pictures with embedded line breaks.
            commands = "".join(
                f"say: {{value:{expr}}}\n" for _, call, ref in batch for expr in (call, ref)
            )
            source = setup + "\n" + commands
            if write_yu is not None and group != "files":
                write_yu.mkdir(parents=True, exist_ok=True)
                (write_yu / f"{name}.yu").write_text(source, encoding="utf-8")
            result = subprocess.run([cli, "run"], input=source, text=True, capture_output=True, timeout=120)
            output = result.stdout.splitlines()
            if result.returncode or len(output) != 2 * len(batch):
                raise AssertionError(f"{name}\n{result.stderr}\n{commands}\n{result.stdout[:180]}")
            for i, (key, call, ref) in enumerate(batch):
                a, b = output[2 * i : 2 * i + 2]
                if a != b:
                    raise AssertionError(f"{name}\n{call} = {a[:300]}\n{ref} = {b[:300]}")
                tested[key] += 1
            print(name, "passed")
    expected = declarations()
    if expected != tested:
        raise AssertionError(f"missing {expected - tested}, unexpected {tested - expected}")
    names = {name for _, name in tested}
    print(f"{sum(tested.values())} Bioc method checks matched ({len(names)} distinct names)")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("--write-yu", type=Path, help="save host-independent inputs for Wasm replay")
    args = parser.parse_args()
    verify(args.cli.resolve(), args.write_yu)

//! Public Bioconductor-style containers, statistics and pictures.
//! Live R package comparisons are in tools/bioc/compare.py.
use super::{RunError, close, execute, roots};

#[test]
fn assay_construction_exposes_its_array_input_before_any_call() {
    let types = std::thread::Builder::new()
        .stack_size(8 << 20)
        .spawn(|| {
            // Inspect the original schemes without calling the functions.
            // A plain use only makes the names available inside this script.
            let source = r#"use std::bioc::{annotation_ids, check_assay, experiment_assays}
use std::stats::table::column_at
our use column_at
our use annotation_ids
our use check_assay
our use experiment_assays"#;
            let (_, types) = super::Prelude::standard()
                .unwrap()
                .inspect_script(source.into())
                .unwrap();
            types
        })
        .unwrap()
        .join()
        .unwrap();
    for (name, want) in [
        ("column_at", "int -> list (list str) -> list str"),
        ("annotation_ids", "list (list str) -> list str"),
        ("check_assay", "int -> int -> list (list float) -> ()"),
        (
            "experiment_assays",
            "list (list str) -> list (list str) -> array (array (array float)) -> summarized_experiment",
        ),
    ] {
        let (_, ty) = types.iter().find(|(n, _)| n == name).unwrap();
        assert_eq!(ty.as_deref(), Some(want), "{name}");
    }
}

#[test]
fn native_arrays_and_list_views_preserve_annotations_and_assay_order() {
    let src = r#"use std::bioc::*
use std::bioc::matrix::*
use std::stats::multivariate::*
my xs:array (array (array float)) = [[[1,2,3],[4,5,6]],[[0,1,2],[3,4,5]]]
my e = experiment_assays [["f"],["i"],["j"]] [["s"],["a"],["b"],["c"]] xs
my z = e.with_col_data [["s","time"],["c","8"],["a","3"],["b","4"]]
my t = (z.subset_experiment [1,0] [2,0]).select_assays [1,0]
my data:array (array float) = t.assay_array_at 0
my row:array float = data[0]
(row,t.row_ids,t.col_ids)
t.col_data
data.row_sums
transpose (t.assay_at 1)
my y = e.with_assay_at 1 [[31,32,33],[34,35,36]]
(y.assays[1][0],xs[1][0],e.assays[1][0])
((e.take_features []).experiment_size.samples,(e.take_samples []).assays)"#;
    assert_eq!(
        roots(src),
        [
            r#"([5.0, 3.0], ["j", "i"], ["c", "a"])"#,
            r#"[["s", "time"], ["c", "8"], ["a", "3"]]"#,
            "[8.0, 2.0]",
            "[[6.0, 3.0], [4.0, 1.0]]",
            "([31.0, 32.0, 33.0], [0.0, 1.0, 2.0], [0.0, 1.0, 2.0])",
            "(3, [[[], []], [[], []]])",
        ]
    );
}

#[test]
fn combining_experiments_matches_the_shared_axis_by_exact_id() {
    let src = r#"use std::bioc::*
my a = experiment_table [["id","01","1"],["b","1","2"],["a","3","4"]]
my b = summarized ["a","b"] ["2"] [[5],[6]]
my c = summarized ["c"] ["1","01","2"] [[7,8,9]]
my z = (a.combine_samples b).combine_features c
(z.row_ids,z.col_ids)
z.assay_at 0
z.align_samples(["1","2","01"]).assay_at 0"#;
    assert_eq!(
        roots(src),
        [
            r#"(["b", "a", "c"], ["01", "1", "2"])"#,
            "[[1.0, 2.0, 6.0], [3.0, 4.0, 5.0], [8.0, 7.0, 9.0]]",
            "[[2.0, 6.0, 1.0], [4.0, 5.0, 3.0], [7.0, 9.0, 8.0]]",
        ]
    );
}

#[test]
fn keyed_annotations_and_subset_keep_textual_ids_and_every_assay() {
    let src = r#"use std::bioc::*
my e = (summarized ["02","2"] ["a","b","c"] [[1,2,3],[4,5,6]]).add_assay [[7,8,9],[10,11,12]]
my units = [["field","unit"],["2","s"],["02","m"]]
my zones = [["key","area"],["c","x+y"],["b",""],["a","x+y"]]
my z = (annotate_features units e).annotate_samples zones
my sub = subset_ids ["2","02"] ["c","b"] z
(feature_annotations sub,sample_annotations sub)
sub.assays
(z.sample_groups_at(1).levels,z.sample_groups_at(1).indices)
((feature_groups_at 1 sub).levels,e.row_data,e.col_data)
my empty = (z.select_sample_ids []).select_feature_ids []
(empty.row_data,empty.col_data,empty.assays)
(z.annotate_samples [["k"],["b"],["c"],["a"]]).col_data"#;
    assert_eq!(
        roots(src),
        [
            r#"([["id", "unit"], ["2", "s"], ["02", "m"]], [["id", "area"], ["c", "x+y"], ["b", ""]])"#,
            "[[[6.0, 5.0], [3.0, 2.0]], [[12.0, 11.0], [9.0, 8.0]]]",
            r#"(["x+y", ""], [[0, 2], [1]])"#,
            r#"(["s", "m"], [["id"], ["02"], ["2"]], [["id"], ["a"], ["b"], ["c"]])"#,
            r#"([["id", "unit"]], [["id", "area"]], [[], []])"#,
            r#"[["id", "area"], ["a", "x+y"], ["b", ""], ["c", "x+y"]]"#,
        ]
    );
}

#[test]
fn replacing_side_data_then_reordering_by_id_keeps_independent_snapshots() {
    let src = r#"use std::bioc::*
use std::bioc::single_cell::*
my main = summarized ["x","y"] ["b","a","c"] [[1,2,3],[4,5,6]]
my side = summarized ["v"] ["a","c","b"] [[8,9,7]]
my s = ((single_cell main).add_alt_exp side).add_reduced_dim ["c","a","b"] [[30],[20],[10]]
my r = s.with_reduced_dim_at 0 ["a","b","c"] [[21,22],[11,12],[31,32]]
my t = (r.with_alt_exp_at 0 main).annotate_samples [["k","zone"],["a","A"],["c","A"],["b","B"]]
my u = t.subset_ids ["y"] ["c","b"]
(u.sample_annotations,u.assay_at 0,u.reduced_dim_at 0)
(u.alt_exp_at(0).sample_annotations,u.alt_exp_at(0).assay_at 0)
(s.reduced_dim_at 0,s.alt_exp_at(0).assay_at 0)
my both = (t.add_alt_exp side).add_reduced_dim ["c","b","a"] [[3],[1],[2]]
((both.select_reduced_dims [1,0]).reduced_dim_at 0,(both.select_alt_exps [1]).alt_exp_at(0).row_ids)
my empty = (both.select_sample_ids []).select_alt_exps []
(empty.reductions,empty.alternatives,empty.sample_annotations)"#;
    assert_eq!(
        roots(src),
        [
            r#"([["id", "zone"], ["c", "A"], ["b", "B"]], [[6.0, 4.0]], [[31.0, 32.0], [11.0, 12.0]])"#,
            r#"([["id"], ["c"], ["b"]], [[3.0, 1.0], [6.0, 4.0]])"#,
            "([[10.0], [20.0], [30.0]], [[7.0, 8.0, 9.0]])",
            r#"([[1.0], [2.0], [3.0]], ["v"])"#,
            r#"([[], []], [], [["id", "zone"]])"#,
        ]
    );
}

#[test]
fn projected_primary_fields_repeat_without_replacing_observation_ids() {
    let src = r#"use std::bioc::*
use std::bioc::multi_assay::*
my e = experiment [["id"],["x"]] [["obs","day"],["a","1"],["b","2"],["c","3"]] [[1,2,3]]
my m = multi_assay [["site"],["P"],["Q"],["R"]] [e] [[1,0,1]]
my zones = [["ID","zone"],["Q","west"],["R","south"],["P","east"]]
my t = m.annotate_primaries zones
my s = t.select_primary_ids ["R","Q"]
(s.primary_ids,s.sample_map,s.primary_counts)
my a = s.annotated_experiment_at 0
(a.sample_annotations,a.assays)
((m.with_primary_data zones).primary_data,m.primary_data)
((t.select_primary_ids ["R"]).annotated_experiment_at 0).col_data"#;
    assert_eq!(
        roots(src),
        [
            r#"(["R", "Q"], [[1, 1]], [[0], [2]])"#,
            r#"([["obs", "day", "zone"], ["a", "1", "west"], ["c", "3", "west"]], [[[1.0, 3.0]]])"#,
            r#"([["ID", "zone"], ["P", "east"], ["Q", "west"], ["R", "south"]], [["site"], ["P"], ["Q"], ["R"]])"#,
            r#"[["obs", "day", "zone"]]"#,
        ]
    );
}

#[test]
fn single_cell_views_take_the_same_samples_on_opposite_axes() {
    let src = r#"use std::bioc::*
use std::bioc::single_cell::*
use std::bioc::pcatools::*
my e = summarized ["x"] ["a","b","c"] [[1,2,3]]
my r = (e.take_samples [2,0,1]).assay_pca 0
my side = summarized ["offset"] ["c","b","a"] [[7,6,5]]
my s = ((single_cell e).add_alt_exp side).add_pca r
my sub = s.select_cells [2,0]
(sub.col_ids,sub.reduced_dim_at 0)
(sub.alt_exp_at(0).col_ids,sub.swap_alt_exp(0).assay_at 0)
(sub.select_cells []).reduced_dim_at 0"#;
    assert_eq!(
        roots(src),
        [
            r#"(["c", "a"], [[1.0], [-1.0]])"#,
            r#"(["c", "a"], [[7.0, 5.0]])"#,
            "[]",
        ]
    );
}

#[test]
fn a_primary_selection_keeps_repeated_readings_in_their_source_order() {
    let src = r#"use std::bioc::*
use std::bioc::multi_assay::*
use std::stats::*
my p = [["site"],["P"],["Q"],["R"]]
my a = summarized ["x"] ["a1","a2","a3","a4"] [[1,3,5,7]]
my b = summarized ["y"] ["b1","b2"] [[6,4]]
my m = multi_assay p [a,b] [[1,0,1,2],[2,1]]
(m.primary_counts,m.complete_primaries)
my s = m.select_primaries [2,1]
(s.sample_map,s.experiment_at(0).col_ids)
s.primary_groups_at 0
m.intersect_columns.merge_replicates.experiment_at(0).assay_at 0
my high = m.merge_replicates_by maximum
(high.experiment_at(0).assay_at 0,high.experiment_at(1).col_ids)
(m.select_primaries []).merge_replicates.primary_counts"#;
    assert_eq!(
        roots(src),
        [
            "([[1, 0], [2, 1], [1, 1]], [false, true, true])",
            r#"([[0, 1, 1], [0, 1]], ["a4", "a1", "a3"])"#,
            "[[0], [1, 2]]",
            "[[3.0, 7.0]]",
            r#"([[3.0, 5.0, 7.0]], ["Q", "R"])"#,
            "[]",
        ]
    );
}

#[test]
fn block_reads_and_composed_views_evaluate_only_selected_entries() {
    let src = r#"use std::bioc::delayed::*
use std::bioc::matrix::*
struct board {size:int} with:
    impl MatrixSource:
        pub b.matrix_rows = b.size
        pub b.matrix_cols = b.size
        pub b.matrix_value ij =
            if ij[1] > 2: builtin::abort "unrequested column"
            1.0*(10*ij[0]+ij[1])
matrix_block [3,0] [2,0,2] (board {size:50000})
my m = delayed 4 3: \i j -> 1.0*(10*i+j)
my sub = (m.delayed_map (\x -> -x)).delayed_subset [2,1] [2,0]
sub.delayed_transpose.realize
my step a i rows = a+[i,builtin::length rows]
m.fold_row_blocks 3 [] step
m.realize.col_medians
m.realize.row_ranks"#;
    assert_eq!(
        roots(src),
        [
            "[[32.0, 30.0, 32.0], [2.0, 0.0, 2.0]]",
            "[[-22.0, -12.0], [-20.0, -10.0]]",
            "[0, 3, 3, 1]",
            "[15.0, 16.0, 17.0]",
            "[[1.0, 2.0, 3.0], [1.0, 2.0, 3.0], [1.0, 2.0, 3.0], [1.0, 2.0, 3.0]]",
        ]
    );
}

#[test]
fn block_results_infer_nested_rows_and_skip_empty_inputs() {
    let src = r#"use std::bioc::matrix::*
use std::bioc::delayed::*
my stream = delayed 4 2: \i j -> 1.0*(2*i+j)
my step acc i block = acc+[(i,block.row_sums)]
my reduce = stream.fold_row_blocks 3
reduce [] step
fold_row_blocks 3 [] step stream
stream.map_row_blocks 3: \i block -> (i,block.row_sums)
stream.fold_row_blocks 2 [] (\a i block -> a+[block])
stream.map_row_blocks 3: \i block -> block
my empty = delayed 0 3: \i j -> builtin::abort "read past the end"
empty.fold_row_blocks 3 [] step
empty.map_row_blocks 3: \i block -> block
stream.fold_row_blocks 7 [7] (\acc i block -> acc+[i])"#;
    let totals = "[(0, [1.0, 5.0, 9.0]), (3, [13.0])]";
    assert_eq!(
        roots(src),
        [
            totals,
            totals,
            totals,
            "[[[0.0, 1.0], [2.0, 3.0]], [[4.0, 5.0], [6.0, 7.0]]]",
            "[[[0.0, 1.0], [2.0, 3.0], [4.0, 5.0]], [[6.0, 7.0]]]",
            "[]",
            "[]",
            "[7, 0]",
        ]
    );
}

#[test]
fn truncated_pca_preserves_the_full_variance_denominator_and_projects_by_id() {
    let src = r#"use std::bioc::*
use std::bioc::pcatools::*
use std::stats::methods::*
my x:array (array float) = [[-1,1,0,0],[0,0,-2,2]]
my e = array_experiment x
my full = e.assay_pca 0
my converted:array (array float) = assay_array x
my f = pca_array(rank=just 1,converted)
my basis:array (list float) = f.loadings
my scores:array (list float) = f.rotated
my retained:array float = f.variance
(basis[1],scores[2],retained)
f.project_assay 0 (e.take_samples [])
(f.kept,f.get_components [0],f.variance)
(full.get_vars [1,0],full.cumulative_variance)
my count p fit = case fit.components_for_variance p:
    nil -> -1
    just n -> n
[count 0.0 f,count 80.0 f,count 80.01 f,count 80.01 full,count 100.0 full]
(full.get_loadings [0],full.get_scores [1])
my new_data = summarized ["1","extra","0"] ["s"] [[4],[999],[7]]
f.project_assay 0 new_data
f.reconstruct.assay_at 0
f.top_loadings(0,1).indices
my m = e.assay_at 0
(m.pca_tools.kept,pca_tools(remove_var=just 0.0,m).kept,pca_tools(remove_var=just 1.0,m).kept)
"#;
    assert_eq!(
        roots(src),
        [
            "([1.0], [-2.0], [80.0])",
            "[]",
            r#"([0, 1], ["PC1"], [80.0])"#,
            "([20.0, 80.0], [80.0, 100.0])",
            "[0, 1, -1, 2, 2]",
            "([[0.0], [1.0]], [[-1.0], [1.0], [0.0], [0.0]])",
            "[[4.0]]",
            "[[0.0, 0.0, 0.0, 0.0], [0.0, 0.0, -2.0, 2.0]]",
            "[1]",
            "([0, 1], [1, 0], [1])",
        ]
    );
    reject(
        src,
        "(f.biplot_data 0 0 1).indices",
        "two distinct components",
    );
    reject(src, "count 101.0 full", "percentage outside");
    reject(src, "count (-0.01) full", "percentage outside");
}

#[test]
fn more_features_than_samples_and_nonrepresentable_midpoints() {
    close(
        r#"use std::bioc::pcatools::*
use std::stats::matrix::*
my wide = pca_tools([[1,2,3],[2,4,6],[1,2,3],[3,3,3]])
my gram = crossprod wide.loadings
wide.variance[0]
wide.sdev[0]
wide.rotated[2][0]
gram[0][0]
gram[1][1]
gram[2][2]
gram[0][1]
gram[0][2]
gram[1][2]
my exact = pca_tools([[1.0e16,1.0e16+2.0]])
exact.rotated[0][0]
exact.rotated[1][0]"#,
        &[
            100.0,
            6_f64.sqrt(),
            6_f64.sqrt(),
            1.,
            1.,
            1.,
            0.,
            0.,
            0.,
            -1.,
            1.,
        ],
    );
}

#[test]
fn horn_stops_at_the_first_failure_and_eigencor_uses_explicit_masks() {
    let src = r#"use std::bioc::*
use std::bioc::pcatools::*
use std::stats::infer::*
use std::stats::adjust::*
my r = parallel_selection 0.5 [6,3,1] [[7,5],[3,4],[0,0]]
(r.n,r.proportions)
find_elbow_point [40,35,15,6,4]
my meta = [["id","linear","constant","partial"],["2","3","9","NA"],["3","4","9","4"],
            ["1","2","9","2"],["0","1","9","1"]]
my e = (matrix_experiment [[1,2,3,4]]).with_col_data meta
my fit = e.assay_pca 0
my t = fit.eigencor [0] [1,2,3]
(t.present,t.n,t.estimate 0 1)
my u = fit.eigencor_by spearman_test benjamini_hochberg [0] [1,3]
(u.fields,u.present)
my v = parallel_assay_pca(threshold=1.0,8,2,0,e)
(v.n,v.permuted)"#;
    assert_eq!(
        roots(src),
        [
            "(1, [0.5, 1.0, 0.0])",
            "4",
            "([[true, false, true]], [[4, 4, 3]], opt::nil)",
            r#"(["linear", "partial"], [[true, true]])"#,
            "(1, [[100.0, 100.0]])",
        ]
    );
}

fn reject(setup: &str, call: &str, reason: &str) {
    let src = format!("{setup}\n{call}");
    let result = execute(&src, &mut Vec::new());
    assert!(
        matches!(&result, Err(RunError::Abort(message)) if message.contains(reason)),
        "{src}\n{result:?}"
    );
}

#[test]
fn empty_boundaries_affect_overlap_and_partition_but_never_coverage() {
    let src = r#"use std::bioc::ranges::*
use std::bioc::vectors::*
my x = iranges [4,8,10,12,25] [4,0,4,0,0]
my h = x.find_overlaps x
(h.queries,h.subjects,h.query_counts,h.subject_counts)
x.count_overlaps x
x.overlaps_any x
(x.reduce_ranges.starts,x.reduce_ranges.widths)
(x.disjoin_ranges.starts,x.disjoin_ranges.widths)
my gap = x.gaps 1 12
(gap.starts,gap.widths)
my y = ranges_from_ends [1,8,11] [5,11,16]
((x.intersect_ranges y).starts,(x.setdiff_ranges y).widths)
my totals = x.coverage
(totals.values,totals.lengths,totals.sum_runs)
(totals.window_runs 2 7).decode_runs
my z = iranges [] []
(z.coverage.size,(z.find_overlaps x).subject_counts)"#;
    assert_eq!(
        roots(src),
        [
            "([0, 2, 2, 3], [0, 2, 3, 2], [1, 0, 2, 1, 0], [1, 0, 2, 1, 0])",
            "[1, 0, 2, 1, 0]",
            "[true, false, true, true, false]",
            "([4, 10, 25], [4, 4, 0])",
            "([4, 10, 12], [4, 2, 2])",
            "([1, 8], [3, 2])",
            "([4, 10], [2])",
            "([0, 1, 0, 1, 0], [3, 4, 2, 4, 11], 8)",
            "[0, 1, 1, 1, 1, 0, 0]",
            "(0, [0, 0, 0, 0, 0])",
        ]
    );
}

#[test]
fn run_cursors_skip_zero_lengths_and_preserve_negative_interval_boundaries() {
    let src = r#"use std::bioc::ranges::*
use std::bioc::vectors::*
my v = runs [8,-1,5,-1,0,7] [0,2,0,1,1,0]
(v.values,v.lengths,v.ends,v.decode_runs)
my empty = runs [9,-1,0] [0,0,0]
(empty.size,empty.ends,empty.decode_runs)
my x = iranges [-3,-5,-2,-3,-5] [2,4,0,0,0]
my queries = iranges [-3,-5,-4,-2,-6] [0,0,1,0,2]
my h = queries.find_overlaps x
(h.queries,h.subjects,h.query_counts)
queries.count_overlaps x
my w = x.weighted_coverage (-7) 8 [2,-1,91,30,10]
(w.values,w.lengths,w.sum_runs)
(x.coverage_window (-3) 0).decode_runs"#;
    assert_eq!(
        roots(src),
        [
            "([-1, 0], [3, 1], [3, 4], [-1, -1, -1, 0])",
            "(0, [], [])",
            "([0, 2, 3, 3, 4, 4], [1, 1, 0, 1, 1, 4], [1, 0, 1, 2, 2])",
            "[1, 0, 1, 2, 2]",
            "([0, -1, 1, 0], [2, 2, 2, 2], 0)",
            "[]",
        ]
    );
}

#[test]
fn coverage_and_run_windows_keep_exact_positions_beyond_binary64() {
    let src = r#"use std::bioc::ranges::*
use std::bioc::vectors::*
use std::stats::*
order [1.5,2.0,-1.0,1.5]
my adjacent = iranges [9007199254740993,9007199254740992] [1,1]
(adjacent.reduce_ranges.starts,adjacent.reduce_ranges.widths)
my x = iranges [9007199254740995,9007199254740992] [2,2]
x.reduce_ranges.starts
my y = x.coverage
(y.size,y.lengths)
y.window_runs(9007199254740991,5).decode_runs
y.run_at 9007199254740993
my z = runs [4,2,4] [10000000000000000,0,3]
(z.values,z.lengths,z.run_id 10000000000000002)
(rle [7,7,1,1,7]).decode_runs"#;
    assert_eq!(
        roots(src),
        [
            "[2, 0, 3, 1]",
            "([9007199254740992], [2])",
            "[9007199254740992, 9007199254740995]",
            "(9007199254740996, [9007199254740991, 2, 1, 2])",
            "[1, 1, 0, 1, 1]",
            "0",
            "([4], [10000000000000003], 0)",
            "[7, 7, 1, 1, 7]",
        ]
    );
}

#[test]
fn pca_figures_are_ordinary_pictures_with_retained_labels() {
    let src = r#"use std::bioc::*
use std::bioc::pcatools::*
use std::mark::stats::*
use std::mark::pcatools::*
my meta = [["id","zone","time"],["a","left","1"],["b","right","3"],
            ["c","left","2"],["d","right","6"]]
my e = experiment [["id"],["width"],["delay"]] meta [[1,3,1,2],[4,2,9,3]]
my fit = e.assay_pca 0
fit.screeplot.contents == (screeplot fit).contents
fit.plot_loadings(0,2).contents.contains "width"
fit.biplot(0,1,0).contents.contains "PC2"
fit.biplot_by(1,0,1,2).contents.contains "left"
my enclosed = fit.biplot_encircled 1 0 1 2
enclosed.contents.len > fit.biplot_by(1,0,1,2).contents.len
fit.pairsplot([1,0]).contents.contains "PC1"
fit.eigencorplot([0,1],[2]).contents.contains "time""#;
    assert_eq!(roots(src), ["true"; 7]);
}

#[test]
fn pca_group_keys_match_the_selected_annotations_and_probability_cutoffs() {
    let src = r#"use std::bioc::*
use std::bioc::pcatools::*
use std::mark::pcatools::*
use std::stats::infer::*
use std::stats::adjust::*
my meta = [["id","zone","shift","time"],["a","left","day","1"],["b","right","day","3"],
            ["c","left","night","2"],["d","right","night","6"]]
my e = experiment [["id"],["width"],["delay"]] meta [[1,3,1,2],[4,2,9,3]]
my fit = e.assay_pca 0
my figure = fit.biplot_shaped 1 2 1 0 0
my pairs = fit.pairsplot_shaped 1 2 [1,0]
my labels = ["zone","left","right","shift","day","night","PC2","PC1"]
labels.map: \s -> figure.contents.contains s and pairs.contents.contains s
fit.screeplot_marked(0).contents.contains "Keep  0   /   0\u{25}"
fit.screeplot_marked(2).contents.contains "100.0\u{25}"
fit.pairsplot_by(1,[0,1]).contents.contains "right"
my tests = fit.eigencor_by spearman_test holm [0,1] [3]
fit.eigencorplot_by(spearman_test,holm,[0,1],[3]).contents == (eigen_heatmap tests).contents
my r = eigen_correlations {
    components:["PC"],fields:["a","b","c","d","e"],n:[[4,4,4,4,0]],
    present:[[true,true,true,true,false]],estimates:[[0.1,0.2,0.3,0.4,0.5]],
    p_values:[[0.0,0.0,0.0,0.0,0.0]],adjusted:[[0.05,0.01,0.001,0.0009,0.0]]}
my content = (eigen_heatmap_stars r).contents
content.contains "0.20 *"
content.contains "0.30 **"
content.contains "0.40 ***"
not (content.contains "0.10 *")
content.contains "—""#;
    assert_eq!(
        roots(src),
        [
            "[true, true, true, true, true, true, true, true]",
            "true",
            "true",
            "true",
            "true",
            "true",
            "true",
            "true",
            "true",
            "true",
        ]
    );
    let base = src.split("my figure =").next().unwrap();
    reject(base, "fit.screeplot_marked 3", "out of bounds");
    reject(base, "fit.screeplot_marked (-1)", "out of bounds");
    reject(base, "fit.pairsplot_shaped 1 2 [0,0]", "repeated component");
}

#[test]
fn encircled_groups_keep_padding_for_single_repeated_and_collinear_points() {
    let src = r#"use std::mark::pcatools::*
use std::mark::drawing::*
my single = encircle 2 [pt 5 7]
my repeated = encircle 2 [pt 5 7,pt 5 7,pt 5 7]
my line_group = encircle 2 [pt 5 7,pt 3 7,pt 1 7]
my extents g =
    (g.steps[0].points[0].x,g.steps[6].points[0].y,
     g.steps[12].points[0].x,g.steps[18].points[0].y)
extents single
extents repeated
extents line_group
line_group.steps[24].command"#;
    assert_eq!(
        roots(src),
        [
            "(7.0, 9.0, 3.0, 5.0)",
            "(7.0, 9.0, 3.0, 5.0)",
            "(7.0, 9.0, -1.0, 5.0)",
            r#""Z""#,
        ]
    );
}

#[test]
fn invalid_inputs_are_rejected_before_alignment_or_reduction() {
    let setup = r#"use std::bioc::*
use std::bioc::single_cell::*
use std::bioc::multi_assay::*
use std::bioc::pcatools::*
use std::bioc::ranges::*
use std::bioc::vectors::*
use std::bioc::delayed::*
my e = summarized ["x"] ["a","b"] [[1,2]]
my data = [["id"],["u"]]"#;
    for (call, reason) in [
        (r#"summarized [""] ["s"] [[0]]"#, "empty identifier"),
        (
            r#"summarized ["x"] ["a","a"] [[1,2]]"#,
            "duplicate identifier",
        ),
        (
            r#"e.with_col_data [["id"],["a"],["z"]]"#,
            "unknown identifier",
        ),
        ("e.add_assay [[1,2],[2,3]]", "wrong feature count"),
        ("e.add_assay [[1]]", "wrong sample count"),
        ("e.add_assay [[1.0/0.0,2.0]]", "finite values"),
        ("e.take_samples [1,1]", "duplicate identifier"),
        (r#"e.select_sample_ids ["a","a"]"#, "duplicate identifier"),
        (r#"e.select_feature_ids [""]"#, "empty identifier"),
        (r#"e.subset_ids [] ["c"]"#, "unknown identifier"),
        (
            r#"e.annotate_samples [["k"],["a"]]"#,
            "different identifier sets",
        ),
        (
            r#"e.annotate_features [["k","id"],["x","v"]]"#,
            "duplicate column name",
        ),
        (
            r#"e.annotate_samples [["k"],["a"],["a"]]"#,
            "duplicate identifier",
        ),
        ("(single_cell e).with_alt_exp_at 0 e", "index out of bounds"),
        (
            r#"((single_cell e).add_reduced_dim ["a","b"] [[1],[2]]).with_reduced_dim_at 0 ["a","b"] [[4]]"#,
            "wrong coordinate count",
        ),
        (
            r#"(multi_assay data [e] [[0,0]]).select_primary_ids ["z"]"#,
            "unknown identifier",
        ),
        (
            r#"(multi_assay [["key","id"],["u","name"]] [e] [[0,0]]).annotated_experiment_at 0"#,
            "duplicate column name",
        ),
        ("e.select_assays []", "missing assay"),
        ("e.assay_at (-1)", "index out of bounds"),
        (
            "(single_cell e).add_alt_exp (e.take_samples [1])",
            "different identifier sets",
        ),
        ("multi_assay data [e] [[0]]", "one primary required"),
        ("multi_assay data [e] [[0,1]]", "index out of bounds"),
        ("pca_tools(scale=true, [[1,1],[2,3]])", "constant feature"),
        ("pca_tools(rank=just 2, [[1,2]])", "invalid PCA rank"),
        ("pca_tools([[1],[2]])", "two samples"),
        (
            "pca_tools(remove_var=just 1.1, [[1,2]])",
            "probability outside",
        ),
        ("parallel_pca(1,0,[[1,2]])", "positive iteration count"),
        ("parallel_selection 0.5 [1,2] [[1,1]]", "rank mismatch"),
        ("(e.assay_pca 0).pairs_data [0,0]", "repeated component"),
        ("(delayed_assay 0 e).block [1] [0]", "index out of bounds"),
        ("runs [1] [-1]", "negative run length"),
        ("(rle [1,2]).window_runs 1 2", "invalid run window"),
        ("iranges [3] [-1]", "negative interval width"),
        ("iranges [3,4] [2]", "unequal column lengths"),
    ] {
        reject(setup, call, reason);
    }
}

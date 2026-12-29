//! Assay selection, labels and joins must not force other slots.
use super::{RunError, execute, roots};

const VIEWS: &str = r#"use std::bioc::*
use std::bioc::delayed::*
use std::bioc::sparse::*
use std::bioc::views::*
use std::bioc::pcatools::*
my rd = [["id","unit"],["u","m"],["v","s"],["w","kg"]]
my cd = [["id"],["x"],["y"],["z"],["k"]]
my bad = delayed 3 4 (\i j -> builtin::abort "unused assay")
my m = sparsify [[-1.0,1.0,0.0,0.0],[0.0,0.0,-2.0,2.0],[4.0,4.0,4.0,4.0]]
my e = source_experiment rd cd bad
my v = e.add_source m
"#;
const MATRIX: &str = "[[-1.0, 1.0, 0.0, 0.0], [0.0, 0.0, -2.0, 2.0], [4.0, 4.0, 4.0, 4.0]]";

#[test]
fn lookup_and_both_pca_entries_read_only_the_requested_source() {
    let src = r#"v.row_ids
col_ids v
(v.experiment_size.features,(experiment_size v).assays)
(delayed_assay 1 v).col_sums
(v.delayed_assay 1).row_means
v.assay_array_at 1
assay_at 1 v
my fit = assay_pca(rank=just 1,1,v)
fit.variance
(v.assay_pca 1).xvars
fit.project_assay 1 v"#;
    assert_eq!(
        roots(&format!("{VIEWS}{src}")),
        [
            r#"["u", "v", "w"]"#,
            r#"["x", "y", "z", "k"]"#,
            "(3, 2)",
            "[3.0, 5.0, 2.0, 6.0]",
            "[0.0, 0.0, 4.0]",
            MATRIX,
            MATRIX,
            "[80.0]",
            r#"["u", "v", "w"]"#,
            "[[0.0], [0.0], [-2.0], [2.0]]",
        ]
    );
}

#[test]
fn selection_composes_all_three_indices_before_any_read() {
    let src = r#"my read k i j =
    if i == 1 or j == 0 or j == 2: builtin::abort "unselected cell"
    1.0*(100*k+10*i+j)
my x = source_experiment rd cd (delayed 3 4 (read 0))
my y = x.add_source (delayed 3 4 (read 1))
my z = select_assays [1,0] (subset_experiment [2,0] [3,1] y)
z.as_experiment.assays"#;
    assert_eq!(
        roots(&format!("{VIEWS}{src}")),
        ["[[[123.0, 121.0], [103.0, 101.0]], [[23.0, 21.0], [3.0, 1.0]]]"]
    );
}

#[test]
fn replacing_one_repeated_assay_keeps_the_other_and_empty_axes() {
    let src = r#"my y = v.select_assays [1,1]
my z = (y.subset_experiment [1,0] [2,0,1]).align_samples ["x","z","y"]
z.row_ids
z.col_ids
z.assay_at 1
my t = z.with_source_at 0 (delayed 2 3: \i j -> 1.0*(i+j))
my out = realize_experiment t
out.assays
my again = view_experiment out
(again.take_samples []).experiment_size.samples
(again.take_features []).assay_at 0
(again.take_samples []).assay_at 0"#;
    assert_eq!(
        roots(&format!("{VIEWS}{src}")),
        [
            r#"["v", "u"]"#,
            r#"["x", "z", "y"]"#,
            "[[0.0, -2.0, 0.0], [-1.0, 0.0, 1.0]]",
            "[[[0.0, 1.0, 2.0], [1.0, 2.0, 3.0]], [[0.0, -2.0, 0.0], [-1.0, 0.0, 1.0]]]",
            "0",
            "[]",
            "[[], []]",
        ]
    );
}

#[test]
fn joins_match_the_shared_ids_without_forcing_the_other_assay() {
    let src = r#"my a = v.take_samples [0,1]
my b = v.subset_experiment [1,2,0] [2,3]
my left = combine_samples a b
left.col_ids
(left.delayed_assay 1).realize
my c = take_features [0] v
my d = v.subset_experiment [1,2] [2,0,3,1]
my top = c.combine_features d
top.row_ids
top.assay_at 1
my kept = select_assays [1] top
my tiled = view_experiment kept
(tiled.align_samples ["z","y","x","k"]).assay_at 0
my base = summarized ["r","s"] ["p","q"] [[2,3],[4,5]]
my both = base.add_source (sparsify [[1.0,2.0],[3.0,4.0]])
both.assay_at 0
both.assay_at 1"#;
    assert_eq!(
        roots(&format!("{VIEWS}{src}")),
        [
            r#"["x", "y", "z", "k"]"#,
            MATRIX,
            r#"["u", "v", "w"]"#,
            MATRIX,
            "[[0.0, 1.0, -1.0, 0.0], [-2.0, 0.0, 0.0, 2.0], [4.0, 4.0, 4.0, 4.0]]",
            "[[2.0, 3.0], [4.0, 5.0]]",
            "[[1.0, 2.0], [3.0, 4.0]]",
        ]
    );
}

#[test]
fn elementwise_and_concatenated_views_keep_lazy_branches() {
    let src = r#"my left = m.delayed_subset [0,1,2] [0,1]
my right = m.delayed_subset [0,1,2] [2,3]
(left.delayed_zip (\x y -> x+y) right).realize
(left.delayed_cbind right).realize
((left.delayed_rbind right).delayed_subset [4,0] [1,0]).realize
((bad.delayed_cbind right).delayed_subset [1] [4,5]).realize
((left.delayed_rbind (bad.delayed_subset [1] [2,3])).delayed_subset [0,1] [1]).realize"#;
    assert_eq!(
        roots(&format!("{VIEWS}{src}")),
        [
            "[[-1.0, 1.0], [-2.0, 2.0], [8.0, 8.0]]",
            MATRIX,
            "[[2.0, -2.0], [1.0, -1.0]]",
            "[[-2.0, 2.0]]",
            "[[1.0], [0.0]]",
        ]
    );
}

#[test]
fn keyed_annotations_group_and_subset_before_touching_a_reader() {
    let program = r#"my zones = [["key","zone"],["k","B"],["y","A"],["x","B"],["z","A"]]
my ranges = [["k","scale"],["w","2"],["u","1"],["v","1"]]
my t = (v.annotate_samples zones).annotate_features ranges
my q = t.subset_ids ["w","u"] ["k","x","z"]
(feature_annotations q,sample_annotations q)
(q.sample_groups_at(1).indices,q.feature_groups_at(2).levels)
(q.count,q.assay_at 1,v.sample_annotations)"#;
    assert_eq!(
        roots(&format!("{VIEWS}{program}")),
        [
            r#"([["id", "unit", "scale"], ["w", "kg", "2"], ["u", "m", "1"]], [["id", "zone"], ["k", "B"], ["x", "B"], ["z", "A"]])"#,
            r#"([[0, 1], [2]], ["2", "1"])"#,
            r#"(2, [[4.0, 4.0, 4.0], [0.0, -1.0, 0.0]], [["id"], ["x"], ["y"], ["z"], ["k"]])"#,
        ]
    );
}

#[test]
fn grouped_views_keep_the_other_axis_and_evaluate_only_requested_groups() {
    let src = r#"my zones = [["key","zone"],["k","B"],["y","A"],["x","B"],["z","A"]]
my ranges = [["k","scale"],["w","2"],["u","1"],["v","1"]]
my t = (v.annotate_samples zones).annotate_features ranges
my cols = t.mean_samples_by 1
my rows = t.sum_features_by 2
(cols.count,cols.sample_annotations,cols.row_ids)
cols.assay_at 1
(rows.feature_annotations,rows.col_ids)
rows.assay_at 1
((t.mean_features_by 2).sum_samples_by 1).assay_at 1
my only = delayed 3 4: \i j ->
    if i == 2 and (j == 0 or j == 3): 10.0+j else: builtin::abort "unselected"
my view = t.add_source only
my first xs = xs[0]
my selected = (view.summarize_samples_by 1 first).summarize_features_by 2 first
((selected.take_features [1]).take_samples [0]).assay_at 2"#;
    assert_eq!(
        roots(&format!("{VIEWS}{src}")),
        [
            r#"(2, [["id", "size"], ["B", "2"], ["A", "2"]], ["u", "v", "w"])"#,
            "[[-0.5, 0.5], [1.0, -1.0], [4.0, 4.0]]",
            r#"([["id", "size"], ["1", "2"], ["2", "1"]], ["x", "y", "z", "k"])"#,
            "[[-1.0, 1.0, -2.0, 2.0], [4.0, 4.0, 4.0, 4.0]]",
            "[[0.5, -0.5], [8.0, 8.0]]",
            "[[10.0]]",
        ]
    );
}

#[test]
fn invalid_axes_and_disagreeing_labels_are_checked_without_materialization() {
    for (code, message) in [
        (
            r#"(v.annotate_features [["k","group"],["u","a"],["v","b"],["w",""]]).sum_features_by(2).count"#,
            "empty identifier",
        ),
        (
            r#"(v.summarize_samples_by 0 (\xs -> 1.0/0.0)).assay_at 1"#,
            "nonfinite matrix entry",
        ),
        (
            r#"(v.annotate_features [["k","unit"],["u","a"],["v","b"],["w","c"]]).count"#,
            "duplicate column name",
        ),
        (
            r#"(v.subset_ids ["v","v"] []).count"#,
            "duplicate identifier",
        ),
        (
            r#"(v.select_sample_ids ["missing"]).count"#,
            "unknown identifier",
        ),
        (
            r#"(v.annotate_samples [["k"],["x"],["y"],["z"],["q"]]).count"#,
            "unknown identifier",
        ),
        ("(v.select_assays []).count", "missing assay"),
        ("(v.select_assays [2]).count", "out of bounds"),
        ("(e.with_source_at 1 m).count", "out of bounds"),
        ("(v.take_samples [1,1]).count", "duplicate identifier"),
        (
            "(v.add_source (delayed 2 4 bad.read)).count",
            "wrong feature count",
        ),
        ("(v.combine_samples e).count", "different assay counts"),
        ("(v.combine_features v).count", "duplicate identifier"),
        (
            r#"my other = v.with_row_data [["id","unit"],["u","s"],["v","s"],["w","kg"]]
((v.take_samples [0]).combine_samples (other.take_samples [1])).count"#,
            "incompatible annotations",
        ),
        (
            r#"(bad.delayed_zip (\x y -> x+y) bad.delayed_transpose).rows"#,
            "different matrix shapes",
        ),
        (
            "(bad.delayed_rbind bad.delayed_transpose).rows",
            "incompatible column counts",
        ),
        (
            "(bad.delayed_cbind bad.delayed_transpose).cols",
            "incompatible row counts",
        ),
    ] {
        let result = execute(&format!("{VIEWS}{code}"), &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(reason)) if reason.contains(message)),
            "{code}\n{result:?}"
        );
    }
}

#[test]
fn permutations_and_dense_replacements_do_not_force_adjacent_sources() {
    let src = r#"my p = parallel_assay_pca(rank=just 1,13,3,1,v)
p.original.variance
p.original.xvars
p.original.yvars
my more = add_assay [[4,5,6,7],[4,5,6,7],[4,5,6,7]] v
(more.assay_at 2)[0]
my replacement = with_assay_at 0 [[3,2,1,0],[3,2,1,0],[3,2,1,0]] more
(replacement.assay_at 0)[2]
(replacement.assay_at 1)[0]"#;
    assert_eq!(
        roots(&format!("{VIEWS}{src}")),
        [
            "[80.0]",
            r#"["u", "v", "w"]"#,
            r#"["x", "y", "z", "k"]"#,
            "[4.0, 5.0, 6.0, 7.0]",
            "[3.0, 2.0, 1.0, 0.0]",
            "[-1.0, 1.0, 0.0, 0.0]",
        ]
    );
}

#[test]
fn a_delayed_reader_cannot_hide_a_write_or_output_behind_a_view() {
    use yu_core::effect::nominal::syntax::Cause;
    let lib = super::Prelude::standard().unwrap();
    let source = r#"use std::bioc::*
use std::bioc::delayed::*
use std::bioc::views::*
my table = [["id"],["a"],["b"]]
my trial () =
    my $a = 0
    my m = delayed 2 2 (\i j -> 1.0*(i+j))
    my x = READER
    (source_experiment table table x).as_experiment.assays
trial ()"#;
    for reader in [
        r#"delayed 2 2 (\i j -> {&a += 1; 1.0})"#,
        r#"m.delayed_map (\x -> {println "side";x})"#,
        r#"delayed_zip (\x y -> {println "side";x+y}) m m"#,
    ] {
        let issue = lib
            .compile_script(source.replace("READER", reader).into())
            .err()
            .unwrap();
        assert_eq!(issue.cause, Cause::InconsistentTypes, "{reader}");
    }
    let writing_list = source
        .replace("my $a = 0", "my $a = []")
        .replace("READER", r#"delayed 2 2 (\i j -> {&a = $a+[(i,j)]; 1.0})"#);
    let issue = lib.compile_script(writing_list.into()).err().unwrap();
    assert_eq!(issue.cause, Cause::InconsistentTypes);
    let local = source.replace(
        "READER",
        r#"delayed 2 2 (\i j -> {my $x=0; &x+=1; 1.0*$x})"#,
    );
    assert_eq!(roots(&local), ["[[[1.0, 1.0], [1.0, 1.0]]]"]);
}

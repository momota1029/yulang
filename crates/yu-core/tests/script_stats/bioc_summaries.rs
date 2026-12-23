//! Weighted axes and per-axis selections on finite synthetic measurements.
use super::{RunError, close, execute, roots};

const IMPORTS: &str = r#"use std::bioc::matrix::*
use std::bioc::delayed::*
use std::bioc::sparse::*
"#;

#[test]
fn exact_weighted_moments_keep_implicit_mass_and_distinct_divisors() {
    let src = r#"my xs = [[0.0,2.0,4.0],[3.0,3.0,3.0]]
my ws = [1.0,2.0,1.0]
my ns = [1,2,1]
my d = delayed_rows xs
my m = sparsify xs
my mt = m.sparse_transpose
(xs.row_weighted_vars ws)[0]
(d.row_weighted_sds ws)[0]
(m.row_weighted_pvars ws)[0]
(mt.col_weighted_psds ws)[0]
(m.row_frequency_vars ns)[0]
(mt.col_frequency_sds ns)[0]
(m.row_weighted_vars ws)[1]
(m.row_weighted_sds ws)[1]"#;
    close(
        &format!("{IMPORTS}{src}"),
        &[
            3.2,
            3.2_f64.sqrt(),
            2.0,
            2.0_f64.sqrt(),
            8.0 / 3.0,
            (8.0_f64 / 3.0).sqrt(),
            0.0,
            0.0,
        ],
    );
}

#[test]
fn weighted_roots_survive_intermediate_overflow_and_zero_weights() {
    let src = r#"my huge = sparsify [[1.0e308],[-1.0e308],[1.0e308]]
my w = [1.0e307,1.0e307,0.0]
(huge.col_weighted_sds w)[0]
(huge.col_weighted_psds w)[0]
(huge.col_weighted_medians w)[0]
(huge.col_weighted_mads w)[0]
my tiny = sparsify [[0.0],[1.0e300]]
(tiny.col_weighted_pvars [1.0e300,1.0e-300])[0]
(tiny.col_weighted_medians [1.0e300,1.0e-300])[0]
(tiny.col_frequency_medians [9007199254740992,9007199254740993])[0]"#;
    close(
        &format!("{IMPORTS}{src}"),
        &[
            std::f64::consts::SQRT_2 * 1.0e308,
            1.0e308,
            0.0,
            1.4826e308,
            1.0,
            1.0e-300,
            1.0e300,
        ],
    );
}

#[test]
fn matrix_stats_order_agrees_across_directions_and_array_readers() {
    let src = r#"use std::bioc::*
my a = assay_array [[0.0,0.0,10.0],[0.0,0.0,-10.0]]
my w:array float = [..[1.0,2.0,5.0]]
my m = sparsify_array a
my t = m.sparse_transpose
my d = delayed_array a
(row_weighted_medians_r w a)[0]
(a.row_weighted_mads_r w)[0]
(d.row_weighted_medians_r w)[1]
(m.row_weighted_mads_r w)[1]
(t.col_weighted_medians_r w)[1]
(t.col_weighted_mads_r w)[0]
(a.row_weighted_medians w)[1]"#;
    let med = 40.0 / 7.0;
    let mad = 1.4826 * (240.0 / 49.0);
    close(
        &format!("{IMPORTS}{src}"),
        &[med, mad, -med, mad, -med, mad, -5.0],
    );
}

#[test]
fn median_interpolation_retains_both_boundaries_of_an_implicit_run() {
    let src = r#"my xs = [[0.0,0.0,10.0],[0.0,0.0,-10.0],[0.0,0.0,0.0]]
my w = [1.0,2.0,5.0]
my m = sparsify xs
my t = m.sparse_transpose
my d = delayed_rows xs
(m.row_weighted_medians w)[0]
(t.col_weighted_medians w)[1]
(d.row_weighted_mads w)[0]
(m.row_weighted_mads w)[0]
(m.row_weighted_mads w)[2]
(m.row_frequency_medians [1,2,5])[0]
(m.row_frequency_mads [1,2,5])[1]
(t.col_frequency_medians [1,3,4])[1]
(t.col_frequency_mads [1,3,4])[0]
(m.row_weighted_medians [0.0,3.0,7.0])[0]
(m.row_weighted_medians [0.0,3.0,0.0])[1]"#;
    close(
        &format!("{IMPORTS}{src}"),
        &[
            40.0 / 7.0,
            -5.0,
            7.413,
            7.413,
            0.0,
            10.0,
            0.0,
            -5.0,
            7.413,
            7.0,
            0.0,
        ],
    );
}

#[test]
fn zero_based_ranks_and_predicates_need_no_vector_of_the_full_logical_height() {
    let src = r#"my n = 9007199254740995
my m = sparse_matrix n 3 [0,n-1,1] [0,0,1] [-4.0,2.0,7.0]
m.col_order_stats 0
m.col_order_stats 1
m.col_order_stats (n-2)
m.col_order_stats (n-1)
m.col_collapse [n-1,1,0]
m.col_any 0.0
m.col_all 0.0
my empty = sparse_matrix 0 2 [] [] []
empty.col_any 0.0
empty.col_all 0.0
empty.row_order_stats 0"#;
    assert_eq!(
        roots(&format!("{IMPORTS}{src}")),
        [
            "[-4.0, 0.0, 0.0]",
            "[0.0, 0.0, 0.0]",
            "[0.0, 0.0, 0.0]",
            "[2.0, 7.0, 0.0]",
            "[2.0, 7.0, 0.0]",
            "[true, true, true]",
            "[false, false, true]",
            "[false, false]",
            "[true, true]",
            "[]",
        ]
    );
}

#[test]
fn delayed_collapse_reads_only_selected_entries_in_axis_order() {
    let src = r#"my d = delayed 3 3: \i j ->
    if i+j == 2: 1.0*i else: builtin::abort "unexpected cell"
d.row_collapse [2,1,0]
d.col_collapse [2,1,0]
my x = [[4.0,4.0],[4.0,2.0],[1.0,1.0]]
x.row_any 4.0
x.row_all 4.0
x.col_order_stats 1
x.col_collapse [1,2]"#;
    assert_eq!(
        roots(&format!("{IMPORTS}{src}")),
        [
            "[0.0, 1.0, 2.0]",
            "[2.0, 1.0, 0.0]",
            "[true, true, false]",
            "[true, false, false]",
            "[4.0, 2.0]",
            "[4.0, 1.0]",
        ]
    );
}

#[test]
fn reject_undefined_weights_indices_and_data() {
    let setup = r#"my xs = [[0.0,1.0],[1.0,0.0]]
my d = delayed_rows xs
my m = sparsify xs
"#;
    for (expr, reason) in [
        ("xs.row_weighted_means [1]", "unequal column lengths"),
        ("d.col_weighted_means [0,0]", "finite positive parameter"),
        (
            "(delayed 2 0 (\\i j -> 0.0)).row_weighted_means []",
            "empty sample",
        ),
        (
            "(delayed_rows [[0.0/0.0,1.0]]).row_weighted_means [0,1]",
            "nonfinite",
        ),
        ("d.row_weighted_vars [1.0,0.0]", "two positive"),
        ("m.col_frequency_sds [0,1]", "two observations"),
        ("xs.row_weighted_mads [0,0]", "positive weight"),
        ("m.row_weighted_medians [-1,2]", "negative weight"),
        ("d.col_frequency_mads [-1,4]", "negative frequency"),
        ("xs.col_frequency_vars [2]", "weight length"),
        ("m.col_weighted_psds [2]", "weight length"),
        ("m.row_order_stats 2", "out of bounds"),
        ("xs.col_order_stats (-1)", "out of bounds"),
        ("m.row_collapse [1]", "number of selections"),
        ("d.col_collapse [1,2]", "out of bounds"),
        (
            "(delayed_rows [[0.0/0.0,1.0]]).row_weighted_medians [0,1]",
            "nonfinite",
        ),
        (
            "(delayed_rows [[0.0/0.0,1.0]]).row_weighted_pvars [0,1]",
            "nonfinite",
        ),
    ] {
        let result = execute(&format!("{IMPORTS}{setup}{expr}"), &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(s)) if s.contains(reason)),
            "{expr}: {result:?}"
        );
    }
}

#[test]
fn weighted_means_round_after_the_sum_for_every_storage_and_axis() {
    let src = r#"use std::bioc::missing::*
my w = [1.0,2.0]
my x = [[1.0,-5.0],[7.0,1.0]]
my d = delayed_rows x
my m = sparsify x
x.row_weighted_means w
d.row_weighted_means w
m.row_weighted_means w
(x.with_missing [] []).row_observed_weighted_means w
x.col_weighted_means w
d.col_weighted_means w
m.col_weighted_means w
(m.with_missing [] []).col_observed_weighted_means w
(delayed 0 2 (\i j -> 0.0)).row_weighted_means [1]"#;
    // The exact means are integers. Multiplying by rounded thirds
    // before summing used to give -2.9999999999999996 for the first.
    assert_eq!(
        roots(&format!("{IMPORTS}{src}")),
        [
            "[-3.0, 3.0]",
            "[-3.0, 3.0]",
            "[-3.0, 3.0]",
            "[-3.0, 3.0]",
            "[5.0, -1.0]",
            "[5.0, -1.0]",
            "[5.0, -1.0]",
            "[5.0, -1.0]",
            "[]",
        ]
    );
}

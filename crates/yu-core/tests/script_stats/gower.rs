//! Mixed-column dissimilarities, pair-specific denominators and optional results.
use super::{RunError, close, execute, roots};

const USE: &str = r#"use std::stats::dataframe::*
use std::stats::gower::*
use std::stats::distance::*
my frame = dataframe [int_column "n" [1,2,4,5],
    bool_column "b" [false,false,true,true],str_column "s" ["A","A","B","B"]]
"#;

#[test]
fn prepared_columns_feed_distance_roles_without_materializing_the_square() {
    let code = r#"use std::stats::methods::*
my s = frame.gower
s.point_count
s.gower_pair 1 0
my p = s.gower_details 0 1
(p.columns,p.differences,p.shares,p.count)
(frame.gower_at [2,0]).gower_condensed
my w = frame.gower_by [(gower_symmetric 1).gower_weight 3.0,gower_numeric 0]
(w.gower_pair 0 1,(w.gower_details 1 0).shares)
(s.pam_distances 2).labels
(s.clara_distance_samples 2 [[0,1,2,3]]).fit.labels
s.diana_distance_groups 2
s.linkage_average.cut 2"#;
    assert_eq!(
        roots(&format!("{USE}{code}")),
        [
            "4",
            "opt::just 0.125",
            "([0, 1, 2], [opt::just 0.25, opt::nil, opt::just 0.0], [0.5, 0.0, 0.5], 2)",
            "[opt::just 0.125, opt::just 0.875, opt::just 1.0, opt::just 0.75, opt::just 0.875, opt::just 0.125]",
            "(opt::just 0.0625, [0.75, 0.25])",
            "[0, 0, 1, 1]",
            "[0, 0, 1, 1]",
            "[0, 0, 1, 1]",
            "[0, 0, 1, 1]",
        ]
    );
}

#[test]
fn absence_masks_and_zero_weight_do_not_become_equal_pairs() {
    let code = r#"my y = opt_bool_column "y" [just false,just false,just true,nil]
my x = masked_float_column "a" [0.0,0.0,4.0,0.0/0.0] [true,true,true,false]
my d = dataframe [x,y]
my s = gower_by [gower_weight 0.0 (gower_numeric 0),gower_asymmetric 1] d
s.gower_condensed
my a = s.gower_matrix
(a[0][3],a[3][0],a[3][3],a[2][0])
my p = gower_details 0 1 s
(p.distance,p.differences,p.shares,p.count)
(gower d).gower_pair 0 1
(gower_by [gower_symmetric 1] d).gower_pair 0 1
my empty = gower: dataframe [int_column "q" []]
(empty.gower_condensed,empty.gower_matrix)"#;
    assert_eq!(
        roots(&format!("{USE}{code}")),
        [
            "[opt::nil, opt::just 1.0, opt::nil, opt::just 1.0, opt::nil, opt::nil]",
            "(opt::nil, opt::nil, opt::just 0.0, opt::just 1.0)",
            "(opt::nil, [opt::nil, opt::nil], [0.0, 0.0], 0)",
            "opt::just 0.0",
            "opt::just 0.0",
            "([], [])",
        ]
    );
}

#[test]
fn declared_levels_dense_ranks_and_log_scales_keep_their_own_ranges() {
    let code = r#"my big = (0..<1190).fold 1 (\a _ -> a*2)
my levels = ["lo","mid","gap","hi"]
my d = dataframe [
    int_column "n" [big,big+1,big+4,big+1],
    masked_str_column "v" ["lo","mid","hi","hidden"] [true,true,true,false],
    float_column "z" [-1.7e308,0.0,1.7e308,0.0],
    int_column "p" [1,big,2*big,big],
    float_column "f" [1.0,10.0,100.0,1.0],
    int_column "c" [12,12,12,12]]
my get t i j = distance (gower_by [t] d) i j
get (gower_numeric 0) 0 1
get (gower_nominal 0) 0 1
get (gower_rank 0) 0 1
get (gower_rank 0) 1 3
get (gower_logratio 0) 0 1
get (gower_ordered 1 levels) 0 1
get (gower_numeric 2) 0 1
get (gower_rank 2) 0 1
get (gower_logratio 3) 1 2
get (gower_logratio 4) 1 2
distance (gower_at [2,5] d) 0 2"#;
    close(
        &format!("{USE}{code}"),
        &[
            0.25,
            1.0,
            0.5,
            0.0,
            0.25,
            1.0 / 3.0,
            0.5,
            0.5,
            1.0 / 1191.0,
            0.5,
            0.5,
        ],
    );
}

#[test]
fn eligible_weights_are_scaled_after_masking() {
    let code = r#"my x = int_column "x" [1,2,3]
my y = opt_int_column "y" [nil,just 1,just 1]
my z = float_column "z" [0.0,0.0,1.0]
my d = dataframe [x,y,z]
my terms = [gower_weight 1.0e-307 (gower_numeric 0),
    gower_weight 1.0e308 (gower_numeric 1),gower_weight 1.0e308 (gower_asymmetric 2)]
my s = gower_by terms d
distance s 0 1
distance s 1 2
distance s 0 2"#;
    close(&format!("{USE}{code}"), &[0.5, 0.5, 1.0]);
}

#[test]
fn checked_terms_and_required_pairs_reject_ambiguous_inputs() {
    for (call, reason) in [
        ("gower_at [] frame", "at least one column"),
        ("gower_at [0,0] frame", "repeated column"),
        ("gower_at [3] frame", "column index"),
        ("gower_by [gower_numeric 2] frame", "numeric Gower"),
        ("gower_by [gower_rank 1] frame", "numeric Gower"),
        ("gower_by [gower_asymmetric 2] frame", "binary column"),
        ("gower_by [gower_symmetric 0] frame", "zero or one"),
        ("gower_by [gower_ordered 2 []] frame", "no factor levels"),
        (
            r#"gower_by [gower_ordered 2 ["A","A"]] frame"#,
            "repeated factor",
        ),
        (
            r#"gower_by [gower_ordered 2 ["A"]] frame"#,
            "unknown factor",
        ),
        (
            r#"gower_by [gower_logratio 0] (dataframe [int_column "x" [1,0]])"#,
            "positive values",
        ),
        (
            "gower_weight (-1.0) (gower_nominal 2)",
            "invalid Gower weight",
        ),
        (
            "gower_weight (1.0/0.0) (gower_nominal 2)",
            "invalid Gower weight",
        ),
        (
            "gower_by [gower_weight 0.0 (gower_numeric 0)] frame",
            "no positive",
        ),
        ("gower_pair 4 4 (gower frame)", "invalid point index"),
        ("gower_details (-1) 2 (gower frame)", "invalid point index"),
        ("(gower frame).distance_of [1]", "two indices required"),
        (
            "distance_matrix (gower_at [1] frame)",
            "no comparable Gower columns for rows 0 and 1",
        ),
    ] {
        let result = execute(&format!("{USE}{call}"), &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}\n{result:?}"
        );
    }
}

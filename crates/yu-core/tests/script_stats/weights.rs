use super::{RunError, close, execute};

#[test]
fn a_weight_too_small_to_normalize_can_still_carry_the_variance() {
    close(
        r#"use std::stats::*
my w = [1.0e300,1.0e-300]
my x = [0.0,1.0e300]
weighted_mean w x
weighted_pvariance w x
weighted_mean [1.0e-300,1.0e300] [1.0e300,0.0]
weighted_pvariance [1.0e-300,1.0e300] [1.0e300,0.0]
weighted_mean [1,1] [5.0e-324,5.0e-324]
weighted_mean [1,2,1] [1.0e308,1.0,-1.0e308]"#,
        &[1.0e-300, 1.0, 1.0e-300, 1.0, f64::from_bits(1), 0.5],
    );
}

#[test]
fn relative_weights_and_repeated_rows_have_different_sample_divisors() {
    close(
        r#"use std::stats::methods::*
my x = [1.0,3.0,5.0]
my y = [9.0,5.0,1.0]
my w = [1.0,2.0,1.0]
my counts = [1,2,1]
my rows = [[1,9],[3,5],[5,1]]
x.weighted_mean w
x.weighted_pvariance w
x.weighted_variance w
x.frequency_variance counts
x.weighted_sd w
x.weighted_psd w
x.frequency_sd counts
x.weighted_pearson w y
x.weighted_covariance w y
x.weighted_pcovariance w y
x.frequency_covariance counts y
(rows.weighted_covariance_matrix w)[1][0]
(rows.weighted_empirical_covariance w)[0][1]
(rows.frequency_covariance_matrix counts)[1][0]
(rows.weighted_correlation_matrix w)[0][1]
x.weighted_variance [1.0e307,2.0e307,1.0e307]
x.weighted_variance [1.0e-307,2.0e-307,1.0e-307]"#,
        &[
            3.0,
            2.0,
            3.2,
            8.0 / 3.0,
            3.2_f64.sqrt(),
            2.0_f64.sqrt(),
            (8.0_f64 / 3.0).sqrt(),
            -1.0,
            -6.4,
            -4.0,
            -16.0 / 3.0,
            -6.4,
            -4.0,
            -16.0 / 3.0,
            -1.0,
            3.2,
            3.2,
        ],
    );
}

#[test]
fn weighted_roots_and_products_can_be_finite_even_when_the_squares_are_not() {
    close(
        r#"use std::stats::weights::*
use std::stats::covariance::*
my x = [-1.0e308,1.0e308]
my y = [1.0e-308,-1.0e-308]
weighted_sd [1,1] x
weighted_psd [1,1] x
frequency_sd [1,1] y
weighted_covariance [1,1] x y
weighted_pcovariance [1,1] x y
weighted_pearson [1,1] x y
weighted_variance [1.0e300,1.0e-300] [1,4]
weighted_variance [5.0e-324,1.7976931348623157e308] [4,1]
weighted_variance [1,1] [1.0e16,1.0000000000000002e16]
frequency_variance [9007199254740993,1] [0,1]
frequency_variance [2,0] [5,7]
(weighted_empirical_covariance [1,0] [[5,6],[1,2]])[0][1]"#,
        &[
            2.0_f64.sqrt() * 1e308,
            1e308,
            2.0_f64.sqrt() * 1e-308,
            -2.0,
            -1.0,
            -1.0,
            4.5,
            4.5,
            2.0,
            1.0 / 9007199254740994.0,
            0.0,
            0.0,
        ],
    );
}

#[test]
fn weights_validate_support_lengths_and_denominators() {
    for (expr, reason) in [
        ("weighted_variance [0,1] [1,2]", "two positive"),
        ("weighted_covariance [1,1] [1,2] [3]", "unequal"),
        ("weighted_pcovariance [0,0] [1,2] [1,2]", "positive"),
        ("weighted_sd [-1,2] [2,3]", "negative"),
        ("weighted_psd [1.0/0.0,2] [2,3]", "finite"),
        ("weighted_pearson [1,1,0] [2,2,3] [1,2,3]", "constant"),
        (
            "weighted_correlation_matrix [1,1] [[4,2],[4,8]]",
            "constant",
        ),
        ("weighted_covariance_matrix [1,1] [[2,3],[1]]", "ragged"),
        ("frequency_sd [2,-1] [0,1]", "negative"),
        ("weighted_median([0,0],[4,5])", "positive weight"),
        ("weighted_mad([4,-2],[1,2])", "negative weight"),
        ("weighted_median([0,2],[0.0/0.0,1.0])", "finite"),
        ("weighted_median_r [0,0] [2,3]", "positive weight"),
        ("weighted_mad_r [1,-2] [2,3]", "negative weight"),
        ("weighted_median_r [1,0] [1.0,0.0/0.0]", "finite"),
        ("weighted_mad_r [1.0/0.0] [1]", "finite"),
        ("weighted_median_r [1] [1,2]", "unequal"),
        ("weighted_median_with tie_min [1] [1,2]", "unequal"),
        (
            "weighted_median_with tie_mean [0,0] [1,2]",
            "positive weight",
        ),
        (
            "weighted_median_with tie_max [-1,1] [1,2]",
            "negative weight",
        ),
        (
            "weighted_median_with tie_weighted [1,0] [1,0.0/0.0]",
            "finite",
        ),
        ("frequency_median [0,0] [2,3]", "one observation"),
        ("frequency_mad [0,1,1] [4,5]", "unequal"),
        ("frequency_covariance [1,0] [4,5] [3,2]", "two observations"),
        ("frequency_covariance_matrix [1,1] [[2]]", "unequal"),
    ] {
        let src = format!("use std::stats::weights::*\nuse std::stats::covariance::*\n{expr}");
        let res = execute(&src, &mut Vec::new());
        assert!(
            matches!(&res, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{expr}: {res:?}"
        );
    }
}

#[test]
fn weighted_middle_interpolates_at_mass_centers_and_preserves_tie_order() {
    close(
        r#"use std::stats::methods::*
use std::stats::weights::*
my xs = [0.0,0.0,10.0]
my w = [1.0,2.0,5.0]
xs.weighted_median w
xs.weighted_mad w
xs.weighted_median [2.0,1.0,5.0]
weighted_median(interpolate=false,w,xs)
weighted_mad(interpolate=false,w,xs)
xs.frequency_median [1,2,5]
xs.frequency_mad [1,2,5]
xs.frequency_median [1,3,4]
xs.frequency_mad [1,3,4]
xs.frequency_median [0,0,1]
[1.0,0.0].frequency_median [9007199254740993,9007199254740992]
[1.0,0.0].frequency_median [9007199254740992,9007199254740993]
[1.0e308,-1.0e308].weighted_median [1.0e308,1.0e308]
[1.0e308,-1.0e308].weighted_mad [1.0e308,1.0e308]
[1.0e308,0.0].weighted_median [1.0e-300,1.0e300]
[5.0e-324,1.0e308].weighted_median [1.0,0.0]"#,
        &[
            40.0 / 7.0,
            5.0,
            5.0,
            10.0,
            0.0,
            10.0,
            0.0,
            5.0,
            5.0,
            10.0,
            1.0,
            0.0,
            0.0,
            1.0e308,
            1.0e-292,
            f64::from_bits(1),
        ],
    );
}

#[test]
fn matrix_stats_order_is_opt_in_and_recomputed_for_deviations() {
    // In the first sample the two zeros exchange places. In the
    // second, only the order of their absolute deviations changes.
    close(
        r#"use std::stats::methods::*
use std::stats::weights::*
my x = [3.0,42.0,0.0,1.0,-4.0,0.0,-2.0]
my w = [1.0,0.0,3.0,4.0,5.0,6.0,7.0]
x.weighted_median w
x.weighted_median_r w
weighted_median_r [1,0,6,4,5,3,7] x
weighted_mad_r w x
my y = [0.0,0.0,10.0]
my v = [1.0,2.0,5.0]
y.weighted_median_r v
y.weighted_mad v
y.weighted_mad_r v
weighted_median_r [1,2,3,4,1] [2,-3,-2,1,0]
weighted_mad_r [1,2,3,4,1] [2,-3,-2,1,0]"#,
        &[
            -0.2,
            -8.0 / 13.0,
            -0.2,
            201.0 / 143.0,
            40.0 / 7.0,
            5.0,
            240.0 / 49.0,
            // R's rounded center splits the tie between distances to ±2.
            f64::EPSILON,
            2.0,
        ],
    );
}

#[test]
fn discrete_median_uses_both_sides_of_the_cut_and_only_calls_the_rule_on_ties() {
    close(
        r#"use std::stats::weights::*
use std::stats::methods::*
my xs = [0.0,1.0,10.0,11.0]
my w = [2.0,1.0,2.0,1.0]
xs.weighted_median_with tie_min w
weighted_median_with tie_max w xs
xs.weighted_median_with tie_mean w
weighted_median_with tie_weighted w xs
my lower_quartile cut = 0.75*cut.lower+0.25*cut.upper
weighted_median_with lower_quartile w xs
my reject cut = builtin::abort "no tie expected"
weighted_median_with reject [1,2,0] [9,4,1]
weighted_median_with reject [0,3,0] [7,8,4]
weighted_median_with tie_min [1.0e308,1.0e308,0] [9,4,1]
weighted_median_with tie_max [1.0e308,1.0e308,0] [9,4,1]
weighted_median_with tie_mean [1,1] [1.0e308,1.0e308]
weighted_median_with tie_mean [1.0e308,1.0e308] [-1.0e308,1.0e308]
my v = [0.49999999999999994,0.5]
weighted_median_with tie_mean v [-1,1]
weighted_median_with tie_weighted v [-1,1]"#,
        &[
            1.0,
            10.0,
            5.5,
            5.5,
            3.25,
            4.0,
            8.0,
            4.0,
            9.0,
            1.0e308,
            0.0,
            0.0,
            f64::EPSILON / 4.0,
        ],
    );
}

#[test]
fn r_order_survives_overflow_in_the_total_span_or_deviations() {
    close(
        r#"use std::stats::weights::*
weighted_median_r [1.0e307,3.0e307,4.0e307,5.0e307,6.0e307,7.0e307] [3,0,1,-4,0,-2]
weighted_median_r [1,1] [-1.0e308,1.0e308]
weighted_mad_r [1.0e308,1.0e308] [-1.0e308,1.0e308]
weighted_mad_r [1,6,2] [-1.0e308,1.0e308,1.0e308]
weighted_median_r [0,1,0] [7.0,5.0e-324,8.0]
weighted_mad_r [0,1,0] [7.0,5.0e-324,8.0]"#,
        &[-8.0 / 13.0, 0.0, 1.0e308, 0.0, f64::from_bits(1), 0.0],
    );
}

#[test]
fn paired_masks_and_zero_weights_select_the_same_positions_in_both_columns() {
    assert_eq!(
        super::roots(
            r#"use std::stats::*
my a = [true,false,true,true,true]
my b = [true,true,true,false,true]
my d = complete_pairs a b [2,7,2,9,6] [1,2,3,4,5]
d.x
d.y
my empty = complete_pairs [false,true] [true,false] [8,9] [2,3]
empty.x
empty.y
weighted_pvariance [0,1,0,3] [1.0e308,2.0,-1.0e308,6.0]
weighted_pvariance [0,5,0] [1.0e308,1.0,-1.0e308]"#,
        ),
        [
            "[2.0, 2.0, 6.0]",
            "[1.0, 3.0, 5.0]",
            "[]",
            "[]",
            "3.0",
            "0.0"
        ]
    );
}

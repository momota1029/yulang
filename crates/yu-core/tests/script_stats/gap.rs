//! Gap statistics and explicit reference samples.
use super::{RunError, close, execute, roots};

const USE: &str = r#"use std::stats::gap::*
use std::stats::medoids::*
my x = [[0.0],[1.0],[6.0],[9.0]]
my split k rows = (pam k rows).labels
"#;

#[test]
fn pair_and_centered_forms_do_not_square_extreme_values() {
    let code = r#"gap_log_w 1 [9,9,-3,-3] x
gap_log_w 2 [9,9,-3,-3] x
gap_log_w 3 [9,9,-3,-3] x
gap_log_w 2 [0,0] [[-1.7e308],[1.7e308]]
gap_log_w 1 [0,0] [[-1.7e308],[1.7e308]]
gap_log_w 2 [0,0] [[0.0],[5.0e-324]]
gap_log_w 2 [0,0,1,1] [[1.0e308],[1.0e308],[0.0],[1.0e-299]]
gap_log_w 2 [0,0,0,0] x"#;
    close(
        &format!("{USE}{code}"),
        &[
            0.0,
            2.5_f64.ln(),
            7.0_f64.ln(),
            2.0 * 1.7e308_f64.ln(),
            8.5e307_f64.ln(),
            -2150.0 * 2.0_f64.ln(),
            2.0 * 5.0e-300_f64.ln(),
            27.0_f64.ln(),
        ],
    );
}

#[test]
fn neighboring_rule_and_peak_errors_choose_counts_instead_of_offsets() {
    let code = r#"my pick m x e =
    my c = gap_select m x e
    [c.first,c.largest,c.first_se,c.global_se,c.tibshirani]
my g = [0.0,1.0,2.0,1.0,4.0]
my e = [0.0,1.0,1.0,0.0,0.25]
pick 1.0 g e
pick 0.0 g e
pick 1.0 [0.0,0.0,1.0,1.0] [0.2,0.1,0.4,0.2]
pick 1.0 [0.0] [0.0]
pick 1.5 [-1.7e308,1.7e308] [0.0,1.3e308]
pick 3.0 [-1.7e308,1.7e308] [0.0,1.3e308]"#;
    assert_eq!(
        roots(&format!("{USE}{code}")),
        [
            "[3, 5, 2, 5, 1]",
            "[3, 5, 3, 5, 3]",
            "[1, 3, 1, 3, 1]",
            "[1, 1, 1, 1, 1]",
            "[2, 2, 2, 2, 2]",
            "[2, 2, 1, 1, 1]",
        ]
    );
}

#[test]
fn simulate_once_per_curve_and_resume_at_the_next_table() {
    let code = r#"use std::stats::methods::*
my b = x.gap_box
my a = gap_sample 42 b
my v = b.gap_sample a.seed
my t = b.gap_sample v.seed
my f = x.gap_original 42 3 1 3 split
my fixed = x.gap_from_samples 1 3 split [a.values,v.values,t.values]
my again = gap_summary f.log_w f.simulations
(f.seed,t.seed,fixed.seed)
(fixed.gaps[1]-f.gaps[1],again.errors[0]-f.errors[0])
(f.simulations[0][1]-(a.values.gap_log_curve 1 3 split)[1])
(fixed.selected.first_se,(again.gap_choice 1.0).first_se)
my wide = [[1.0,2.0,0.0,7.0],[3.0,6.0,0.0,7.0],[4.0,8.0,0.0,7.0]]
my region = wide.gap_pca_box
my g = wide.gap_statistic 42 2 2 2 split
(builtin::length region.axes,g.seed)
(gap_sample 42 region).values[1][3]"#;
    assert_eq!(
        roots(&format!("{USE}{code}")),
        [
            "(opt::just 1751246343, 1751246343, opt::nil)",
            "(0.0, 0.0)",
            "0.0",
            "(3, 3)",
            "(1, opt::just 421520601)",
            "7.0",
        ]
    );
}

#[test]
fn summaries_use_sample_variance_and_simulation_adjustment() {
    let code = r#"my g = gap_summary [2.0,4.0] [[2.0,1.0],[4.0,1.0],[6.0,1.0]]
g.gaps[0]
g.gaps[1]
g.errors[0]
g.errors[1]
my never k data = builtin::abort "unexpected fit for one cluster"
(gap_log_curve 2 1 never x)[0]"#;
    close(
        &format!("{USE}{code}"),
        &[2.0, -3.0, 2.0 * (4.0_f64 / 3.0).sqrt(), 0.0, 27.0_f64.ln()],
    );
}

#[test]
fn reject_undefined_logs_malformed_references_and_lost_groups() {
    for (call, reason) in [
        ("gap_log_w 0 [1,1,1,1] x", "positive Gap power"),
        ("gap_log_w 1 [1,2,3,4] x", "zero within-group dispersion"),
        ("gap_log_w 2 [1,2] x", "unequal column lengths"),
        ("gap_log_curve 2 4 split x", "1 to n-1 groups"),
        (
            "gap_log_curve 1 2 (\\k d -> [0,0,0,0]) x",
            "requested 2 groups",
        ),
        ("gap_statistic 42 1 2 2 split x", "at least two reference"),
        ("gap_original 0 3 2 2 split x", "seed outside"),
        (
            "gap_from_samples 1 2 split [x,[[1.0]]] x",
            "reference shape",
        ),
        ("gap_summary [0.0] [[2.0,1.0],[2.0,1.0]]", "curve lengths"),
        ("gap_select 1.0 [0.0] [-1.0]", "negative Gap error"),
        ("gap_select (-1.0) [1.0] [1.0]", "invalid Gap multiplier"),
        ("gap_select 1.0 [] []", "empty Gap curve"),
        ("gap_pca_box [[2.0],[2.0]]", "zero within-group dispersion"),
    ] {
        let result = execute(&format!("{USE}{call}"), &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}\n{result:?}"
        );
    }
}

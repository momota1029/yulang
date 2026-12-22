use super::{RunError, close, execute};

#[test]
fn unequal_cells_distinguish_the_three_null_hypotheses() {
    close(
        r#"use std::stats::methods::*
my a = ["u","u","u","u","u","v","v","v","v","v","v"]
my b = ["c","c","d","d","d","c","c","c","c","d","d"]
my y = [2,4,8,6,7,3,7,8,10,11,12]
my m = y.two_way_anova a b
m.type_i.sum_sq[0]
m.type_ii.sum_sq[0]
m.type_iii.sum_sq[0]
m.type_iii.sum_sq[2]
m.type_ii.residual_ss
m.type_i.residual_df
m.type_i.sum_sq.sum+m.type_i.residual_ss-10.0*y.variance"#,
        &[
            26.20909090909091,
            45.47543859649124,
            45.631578947368425,
            3.0 / 19.0,
            30.5,
            7.0,
            0.0,
        ],
    );
}

#[test]
fn two_conditions_match_the_paired_t_test_and_remove_subject_offsets() {
    close(
        r#"use std::stats::methods::*
my x = [[3,4],[1,4],[2,8],[4,7],[5,3]]
my shifted = [[13,14],[8,11],[15,21],[8,11],[1, -1]]
my r = x.repeated_anova
my t = [3,1,2,4,5].paired_t [4,4,8,7,3]
r.statistic-t.statistic*t.statistic
r.p_value-t.p_value
r.gg.epsilon
r.hf.epsilon
r.hf.p_value-t.p_value
r.residual_ss-shifted.repeated_anova.residual_ss
x.paired_comparisons.adjusted[0]-t.p_value"#,
        &[0.0, 0.0, 1.0, 1.0, 0.0, 0.0, 0.0],
    );
}

#[test]
fn epsilon_corrections_survive_singular_scatter_but_mauchly_needs_full_rank() {
    close(
        r#"use std::stats::methods::*
my s = [[1,3,5],[3,4,5],[2,2,2],[4,1,-2]]
s.sphericity_epsilon.gg
s.sphericity_epsilon.lower_bound
s.repeated_anova.gg.df1"#,
        &[0.5, 0.5, 1.0],
    );
    for (call, reason) in [
        ("[[1],[2],[3]].partial_anova [2] [1,3,2]", "widths"),
        (
            "[[1],[2],[3]].sequential_anova [0,1] [1,3,2]",
            "empty effect",
        ),
        ("[[1,2],[3,5]].repeated_anova", "three subjects"),
        ("[[1,2],[3,5],[2,5]].mauchly_test", "3 conditions"),
        (
            "[[1,3,5],[3,4,5],[2,2,2],[4,1,-2]].mauchly_test",
            "singular or indefinite",
        ),
        (
            "[[1],[2],[3],[4]].nested_f_test [[2],[4],[6],[8]] [0,3,4,2]",
            "rank deficient",
        ),
    ] {
        let src = format!("use std::stats::methods::*\n{call}");
        let r = execute(&src, &mut Vec::new());
        assert!(
            matches!(&r, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {r:?}"
        );
    }
}

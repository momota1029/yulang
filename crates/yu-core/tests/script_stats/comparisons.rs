use super::{RunError, close, execute};

#[test]
fn the_two_group_limits_recover_pooled_and_welch_comparisons() {
    close(
        r#"use std::stats::methods::*
my x = [1,2,5,3]
my y = [6,7,8]
my a = [x,y].tukey_hsd 0.95
my b = [x,y].games_howell 0.95
my pooled = x.pooled_t y
my welch = x.welch_t y
a.estimate[0]-pooled.estimate
a.p_value[0]-pooled.p_value
b.p_value[0]-welch.p_value
a.df[0]-pooled.df
b.df[0]-welch.df
a.lower[0]/(pooled.t_interval 0.95).lower
b.upper[0]/(welch.t_interval 0.95).upper"#,
        &[0., 0., 0., 0., 0., 1., 1.],
    );
}

#[test]
fn simultaneous_bounds_protect_group_contrasts_and_reverse_with_the_sign() {
    close(
        r#"use std::stats::methods::*
my groups = [[3,5,5,8],[7,7,12,15],[15,18,19,21]]
my planned = groups.group_contrast 0.95 [-1,0.5,0.5]
my all = groups.scheffe_contrast 0.95 [-1,0.5,0.5]
my reversed = groups.scheffe_contrast 0.95 [1,-0.5,-0.5]
all.estimate
all.lower+reversed.upper
all.upper+reversed.lower
all.p_value-reversed.p_value
if all.lower < planned.lower and all.upper > planned.upper: 1 else: 0
if all.p_value > planned.p_value: 1 else: 0
my singleton = [[1],[1,2,3],[2,3,4]].tukey_hsd 0.9
singleton.df[2]
singleton.estimate[1]"#,
        &[9., 0., 0., 0., 1., 1., 4., -2.],
    );
}

#[test]
fn the_range_law_exposes_both_tails_and_resolves_small_degrees_of_freedom() {
    close(
        r#"use std::stats::comparisons::*
my r = studentized_range 3 1
r.cdf (-1)
r.pdf (-1)
r.sf 0
r.cdf 0
r.pdf 0
r.ppf 0.9999
(r.cdf 1.0e-9)*1.0e18
qtukey 2 1 0.9999
ptukey 3 27 (qtukey 3 27 0.95)
stukey 2 1 (1.0/0.0)
dtukey 2 (1.0/0.0) 0"#,
        &[
            0.,
            0.,
            1.,
            0.,
            0.,
            13504.744674480698,
            0.27566444771089604,
            9003.163087524004,
            0.95,
            0.,
            0.5641895835477563,
        ],
    );
}

#[test]
fn comparison_domains_reject_unestimable_errors_and_noncontrasts() {
    for (call, reason) in [
        ("ptukey 1 5 0", "two groups"),
        ("qtukey 2 0.9 0.5", "df"),
        ("qtukey 2 3 1", "level"),
        ("group_contrast 0.95 [1,1] [[1,2],[4,6]]", "sum to zero"),
        ("group_contrast 0.95 [0,0] [[1,2],[4,6]]", "positive"),
        (
            "scheffe_contrast 0.95 [-1,1] [[1,2],[3,4],[5,6]]",
            "unequal",
        ),
        ("tukey_hsd 0.9 [[1,1],[2,2]]", "positive"),
        ("games_howell 0.9 [[1,1],[2,2]]", "positive"),
    ] {
        let result = execute(
            &format!("use std::stats::comparisons::*\n{call}"),
            &mut Vec::new(),
        );
        assert!(
            matches!(&result,Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {result:?}"
        );
    }
}

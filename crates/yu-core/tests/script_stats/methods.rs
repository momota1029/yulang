use super::{RunError, close, execute, roots};

#[test]
fn sum_uses_the_element_type_after_map_or_a_literal() {
    let source = r#"use std::stats::methods::*
[1.0e16,1.0,-1.0e16].sum
[[1],[],[2]].sum
[1,2].map(\n -> [n, n * 10]).sum
[1,2].map(\n -> n * 1.0).sum
my empty: list (list int) = []
empty.sum
[].sum"#;
    assert_eq!(
        roots(source),
        ["1.0", "[1, 2]", "[1, 10, 2, 20]", "3.0", "[]", "0.0"]
    );
}

#[test]
fn sum_on_a_method_result_respects_its_element_type_and_nominal_owner() {
    let source = r#"use std::stats::methods::*
([1,2,3,4].window 2).sum
[[1,2],[3,4]].transpose.sum
([1,1].akaike_weights).sum"#;
    assert_eq!(
        roots(source),
        ["[3.0, 5.0, 7.0]", "[1.0, 3.0, 2.0, 4.0]", "1.0"]
    );
}

#[test]
fn a_callers_default_cannot_replace_a_field_in_a_bundled_function() {
    let source = r#"use std::stats::missing::*
pub role Collision 'x:
    pub x.present = 17
impl Collision 'x
pub visible x = x.present
visible true
observed {present:[true,false,true], values:[1,2,3]}"#;
    assert_eq!(roots(source), ["17", "[1, 3]"]);
}

#[test]
fn sources_can_stream_or_materialize_without_losing_element_type() {
    let source = r#"use std::stats::methods::*
struct readings {data:list int, bias:float} with:
    impl Observations:
        pub s.nobs = builtin::length s.data
        pub s.observation i = s.data[i]+s.bias
my xs = readings {data:[3,2,7], bias:0.5}
my average s = s.stream_summary.mean
my column = xs.observations
average xs
average column
average [3,2,7]
column.median
column.quantile 0.25
column.describe.mean
column.rolling_mean 2"#;
    assert_eq!(
        roots(source),
        ["4.5", "4.5", "4.0", "3.5", "3.0", "4.5", "[3.0, 5.0]"]
    );
}

#[test]
fn default_bodies_keep_their_helpers_and_known_fields_take_precedence() {
    let source = r#"use std::stats::methods::*
my mean _ = 17
my data = [1,2.0,3]
my summary = {mean:23, sd:2}
mean data
data.mean
summary.mean
summary.sd
data.sd
data.select([true,false,true]).sum"#;
    assert_eq!(roots(source), ["17", "2.0", "23", "2", "1.0", "4.0"]);
}

#[test]
fn fit_and_predict_can_be_composed_with_a_table_and_a_metric() {
    close(
        r#"use std::stats::methods::*
use std::stats::table::*
my t = delimited "," "x,y\n1,2\n2,3\n3,5\n4,6"
my x = t.required_column "x"
my y = t.required_column "y"
my fit = [x].transpose.lm y
my pred = fit.predict [[5.0],[6.0]]
pred[0]
pred[1]
y.rmse fit.fitted
fit.lm_summary.r_squared"#,
        &[7.5, 8.9, 0.05_f64.sqrt(), 0.98],
    );
}

#[test]
fn law_methods_keep_rare_tails_and_integer_quantiles() {
    close(
        r#"use std::stats::laws::*
my d = normal 0 1
my p = poisson 3
d.between 8.0 8.2
d.cdf 0.0
p.ppf 0.95
p.between 2 4
p.pmf 3 + p.pmf 4"#,
        &[
            5.019025419998241e-16,
            0.5,
            6.0,
            7.875 * (-3.0_f64).exp(),
            7.875 * (-3.0_f64).exp(),
        ],
    );
}

#[test]
fn a_custom_law_can_share_the_sampler_and_interval_code() {
    let source = r#"use std::stats::laws::*
struct coin {p:float} with:
    impl CountLaw:
        pub d.pmf k = if k == 0: 1.0-d.p else if k == 1: d.p else: 0.0
        pub d.at_most k = if k < 0: 0.0 else if k == 0: 1.0-d.p else: 1.0
        pub d.above k = if k < 0: 1.0 else if k == 0: d.p else: 0.0
        pub d.count_quantile q = if q > 1.0-d.p: 1 else: 0
my c = coin {p:0.5}
my batch = draw_counts 42 3 c
count_probability c 0 1
batch.values + (draw_counts batch.seed 2 c).values
((binomial 1 0.5).draw 42 5).values"#;
    assert_eq!(roots(source), ["0.5", "[0, 1, 1, 0, 0]", "[0, 1, 1, 0, 0]"]);
}

#[test]
fn negative_view_sizes_and_reversed_intervals_fail_explicitly() {
    let input = r#"use std::stats::methods::*
struct bad {size:int} with:
    impl Observations:
        pub s.nobs = s.size
        pub s.observation i = 0.0
observations: bad {size:-1}"#;
    for (src, reason) in [
        (input, "negative observation count"),
        (
            "use std::stats::laws::*\n(normal 0 1).between 3.0 0.0",
            "invalid probability interval",
        ),
    ] {
        let result = execute(src, &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(s)) if s.contains(reason)),
            "{result:?}"
        );
    }
}

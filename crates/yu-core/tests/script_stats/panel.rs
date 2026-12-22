use super::{RunError, close, execute};

#[test]
fn compact_ids_accept_signed_values_and_preserve_first_appearance() {
    close(
        r#"use std::stats::methods::*
my ids = [-3,8,1000000000000,-3,8]
my f = ids.factor_ids
f.levels[0]
f.levels[2]
f.sizes[1]
f.codes[3]
my idx = ids.match_ids [8,-3,11]
idx[0]
idx[1]
idx[2]
my z = [1,3,6,5,7].demean ids
z[0]
z[2]
z[4]"#,
        &[-3., 1e12, 2., 0., 1., 0., -1., -2., 0., 2.],
    );
}

#[test]
fn unbalanced_two_way_fit_includes_both_effects_and_does_not_lose_residual_df() {
    close(
        r#"use std::stats::methods::*
my ids = [2,2,2,2,2,3,3,3,4,4,4,4]
my t = [1,2,3,4,5,1,3,4,2,3,4,5]
my x = [[0],[1],[2],[3],[5],[0],[3],[1],[1],[3],[2],[0]]
my y = [0,4,3,5,4,8,10,1,1,1,0,3]
my b = x.two_way_fixed_effects ids t y
b.absorbed
b.df
b.parameter_count
b.estimates.estimate[0]
b.fitted_pairs.fitted[2]-(b.predict_panel [2] [3] [[2]])[0]
b.stderr[0]
(b.two_way_cluster ids t).intersections
(b.cluster ids).df
my u = y.two_way_demean ids t
u[0]+u[5]
u[5]+u[6]+u[7]
u[2]+u[6]+u[9]
(b.poolability x).df1"#,
        &[
            7.,
            4.,
            9.,
            0.4819564569042666,
            0.,
            0.958937675128574,
            12.,
            2.,
            0.,
            0.,
            0.,
            6.,
        ],
    );
}

const DISCONNECTED: &str = r#"use std::stats::methods::*
my i = [1,1,2,2,3,3,4,4]
my t = [1,2,1,2,3,4,3,4]
my x = [[0],[0],[0],[1],[0],[0],[0],[1]]
my y = [1,2,5,8,3,3,4,10]
my b = x.two_way_fixed_effects i t y
"#;

#[test]
fn disconnected_components_share_a_slope_but_not_an_intercept_reference() {
    close(
        &format!(
            "{DISCONNECTED}b.df\nb.absorbed\nb.coefficients[0]\n(b.predict_panel i t x)[1]-b.fitted[1]"
        ),
        &[1., 6., 4., 0.],
    );
    for (call, reason) in [
        ("b.predict_panel [2] [3] [[0]]", "different components"),
        ("b.predict_panel [12] [3] [[0]]", "unknown panel ID"),
        ("b.predict_fixed i x", "need periods"),
        ("(b.cluster [1,1,1,1,1,1,1,1]).df", "two clusters"),
        ("((i.map (\\j -> [j])).fixed_effects i y).df", "absorbed"),
    ] {
        let result = execute(&format!("{DISCONNECTED}{call}"), &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {result:?}"
        );
    }
}

#[test]
fn centering_before_projection_preserves_small_changes_between_large_entity_offsets() {
    close(
        r#"use std::stats::methods::*
my ids = [-3,-3,-3,-3,7,7,7,7]
my x = [[1],[2],[3],[4],[1],[2],[3],[4]]
my shifted = [[1000000000001],[1000000000002],[1000000000003],[1000000000004],[-999999999999],[-999999999998],[-999999999997],[-999999999996]]
my y = [1,2,2,5,9,8,10,12]
my a = x.fixed_effects ids y
my b = shifted.fixed_effects ids y
a.coefficients[0]-b.coefficients[0]
a.stderr[0]-b.stderr[0]
(b.predict_fixed ids shifted)[5]-a.fitted[5]
(b.predict_fixed [-3] [[1000000000005]])[0]-(a.predict_fixed [-3] [[5]])[0]"#,
        &[0., 0., 0., 0.],
    );
}

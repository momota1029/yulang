//! Exact Gaussian conditionals, Student probabilities and optimizer state.
use super::{RunError, close, execute, roots};

const POINTS: &str = r#"use std::stats::*
use std::bioc::tsne::*
use std::stats::distance::*
my x = [[0.0],[1.0],[2.0],[3.0],[4.0]]
my y = [[0.0,0.0],[0.0,0.2],[0.2,-0.1],[-0.5,-0.4],[1.0,0.1]]
my p = x.tsne_probabilities 2.5
"#;

#[test]
fn ties_have_a_lower_bound_and_uniform_conditionals_need_no_finite_width() {
    let body = r#"my lo = perplexity_weights 1 [0.0,0.0,2.0]
my hi = [0.0,1.0,1.0,100.0].perplexity_weights 4.0
lo.weights
lo.effective
lo.bandwidth
hi.weights
hi.bandwidth
my same = [[0.0],[0.0],[0.0],[0.0]]
my flat = same.tsne_probabilities 2
flat.effective
(flat.tsne_objective same).cost
(flat.tsne_objective same).gradient"#;
    assert_eq!(
        roots(&format!("{POINTS}{body}")),
        [
            "[0.5, 0.5, 0.0]",
            "2.0",
            "opt::just 0.0",
            "[0.25, 0.25, 0.25, 0.25]",
            "opt::nil",
            "[3.0, 3.0, 3.0, 3.0]",
            "0.0",
            "[[0.0], [0.0], [0.0], [0.0]]",
        ]
    );
}

#[test]
fn bandwidth_search_avoids_squaring_extreme_distances_in_source_units() {
    let body = r#"my small = [1.0e-280,2.0e-280,3.0e-280].perplexity_weights 1.5
my large = [1.0e280,2.0e280,3.0e280].perplexity_weights 1.5
my mixed = [0.0,1.0e-200,1.0e200].perplexity_weights 2.5
small.weights[0]
large.weights[0]
small.effective
large.effective
mixed.effective
case large.bandwidth:
    just a -> case small.bandwidth:
        just b -> (a/1.0e280)/(b/1.0e-280)
        nil -> 0.0
    nil -> 0.0"#;
    close(
        &format!("{POINTS}{body}"),
        &[0.8708347374484193, 0.8708347374484193, 1.5, 1.5, 2.5, 1.],
    );
}

#[test]
fn joint_masses_kl_and_true_derivatives_are_consistent() {
    let body = r#"my t = p.tsne_matrix
my s = y.student_probabilities
my a = p.tsne_objective y
sum: t.map sum
sum: s.map sum
t[3][3]
t[1][4]-t[4][1]
s[1][4]-s[4][1]
a.cost
sum a.contributions
a.gradient[0][1]
a.gradient[4][0]
sum: a.gradient.map: \v -> v[0]
sum: a.gradient.map: \v -> v[1]"#;
    close(
        &format!("{POINTS}{body}"),
        &[
            1.,
            1.,
            0.,
            0.,
            0.,
            0.4473330170036792,
            0.4473330170036792,
            -0.08700488773522015,
            -0.003624810783691035,
            0.,
            0.,
        ],
    );
}

#[test]
fn split_at_warmup_retains_every_coordinate_gain_and_velocity() {
    let body = r#"my plan = tsne_options(learning_rate=0.5,exaggeration=2.0,3)
my a = p.tsne_from plan 2 y
my b = a.resume_tsne 7
my c = p.tsne_from plan 9 y
my d = p.tsne_seeded plan 29 3 9
my e = (p.tsne_seeded plan 29 3 3).resume_tsne 6
my from = (with_metric euclidean x).tsne_distances 29 2 2 9
my direct = x.tsne 29 2.0 2 9
b.iterations
a.iterations
b.coordinates == c.coordinates
b.velocity == c.velocity
b.gains == c.gains
b.cost < a.cost
d.coordinates == e.coordinates
d.seed == e.seed
a.seed
from.coordinates == direct.coordinates
(c.resume_tsne 0).coordinates == c.coordinates
(p.tsne_from plan 0 y).coordinates == y"#;
    assert_eq!(
        roots(&format!("{POINTS}{body}")),
        [
            "9", "2", "true", "true", "true", "true", "true", "true", "opt::nil", "true", "true",
            "true"
        ]
    );
}

#[test]
fn invalid_probabilities_coordinates_and_plans_abort() {
    let setup = r#"my plan = tsne_options(0)
my broken = tsne_affinities {size:2,target:1.0,joint:[1.0],bandwidths:[],effective:[]}
"#;
    for (call, reason) in [
        ("x.tsne_probabilities 0.5", "perplexity"),
        ("x.tsne_probabilities 5", "perplexity"),
        ("perplexity_weights 1.0 [-0.1,1.0]", "nonnegative distance"),
        ("tsne_options(learning_rate=0.0,0)", "positive parameter"),
        ("tsne_options(momentum=1.1,0)", "probability"),
        ("tsne_options(-1)", "negative t-SNE warmup"),
        ("p.tsne_from plan 2 [[0.0]]", "wrong t-SNE coordinate"),
        ("p.tsne_seeded plan 12 0 2", "dimensions"),
        ("p.tsne_seeded plan 0 1 2", "seed outside"),
        ("p.tsne_from plan (-1) y", "negative t-SNE step"),
        ("[[1.0e300],[-1.0e300]].student_probabilities", "overflow"),
        ("broken.tsne_matrix", "invalid t-SNE probability"),
    ] {
        let result = execute(&format!("{POINTS}{setup}{call}"), &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}\n{result:?}"
        );
    }
}

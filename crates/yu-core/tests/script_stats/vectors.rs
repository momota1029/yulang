use super::{RunError, close, execute, roots};

#[test]
fn a_noncentral_observation_changes_both_t_scale_and_degrees_of_freedom() {
    close(
        r#"use std::stats::vectors::*
my s = [[4,2],[2,10]]
my normal = multivariate_normal [1,2] s
my t = multivariate_t 5 [1,2] s
my a = normal.conditional [0] [5]
my b = t.conditional [0] [5]
my contrast = normal.affine [[1,-1]] [1]
normal.logpdf [1,2]
t.vector_mean[1]
t.vector_covariance[0][0]
a.location[0]
a.shape[0][0]
b.location[0]
b.shape[0][0]
b.df
contrast.location[0]
contrast.shape[0][0]"#,
        &[
            -(6.0 * std::f64::consts::TAU).ln(),
            2.0,
            20.0 / 3.0,
            4.0,
            9.0,
            4.0,
            13.5,
            6.0,
            0.0,
            10.0,
        ],
    );
}

#[test]
fn the_vector_density_role_accepts_models_and_user_types() {
    close(
        r#"use std::stats::vectors::*
use std::stats::methods::*
struct bivariate_standard {bias:float} with:
    impl VectorLaw:
        pub d.log_density x = d.bias-0.5*(x[0]*x[0]+x[1]*x[1])
my a = bivariate_standard {bias: -1.8378770664093455}
my b = multivariate_normal [0,0] [[1,0],[0,1]]
my c = vector_model: \x -> -1.8378770664093455-0.5*(x[0]*x[0]+x[1]*x[1])
my rows = [[1,2],[2,1],[0,0]]
(log_likelihood a rows) - (b.log_likelihood rows)
(c.log_likelihood rows) - (b.log_likelihood rows)
(a.densities rows)[2]
(b.log_densities rows)[1]"#,
        &[
            0.0,
            0.0,
            1.0 / std::f64::consts::TAU,
            -1.8378770664093455 - 2.5,
        ],
    );
}

#[test]
fn a_one_dimensional_t_matches_its_scalar_law_in_the_far_tail() {
    // Student t with df=1 and scale=1 is the standard Cauchy.
    close(
        r#"use std::stats::vectors::*
my t = multivariate_t 1 [0] [[1]]
t.logpdf [1.0e200]
t.pdf [0]
t.pdf [1]"#,
        &[
            -std::f64::consts::PI.ln() - 400.0 * 10.0_f64.ln(),
            1.0 / std::f64::consts::PI,
            1.0 / std::f64::consts::TAU,
        ],
    );
}

#[test]
fn zero_draws_and_reordered_marginals_preserve_coordinates() {
    assert_eq!(
        roots(
            r#"use std::stats::vectors::*
my d = multivariate_normal [1,2,3] [[4,1,0],[1,2,0],[0,0,3]]
my a = d.marginal [2,0]
a.location
a.shape
(d.draw 243 0).seed
(d.draw 243 0).values"#
        ),
        ["[3.0, 1.0]", "[[3.0, 0.0], [0.0, 4.0]]", "243", "[]"],
    );
}

#[test]
fn undefined_moments_and_degenerate_scales_are_rejected() {
    for (call, reason) in [
        (
            "(multivariate_t 1 [0] [[1]]).vector_mean",
            "undefined vector mean",
        ),
        (
            "(multivariate_t 2 [0] [[1]]).vector_covariance",
            "undefined t covariance",
        ),
        (
            "(multivariate_normal [1,1] [[1,1],[1,1]]).dimension",
            "singular",
        ),
        ("(d.conditional [0,1] [0,0]).dimension", "no unobserved"),
        ("(d.marginal [1,1]).dimension", "duplicate"),
        ("(d.marginal [2]).dimension", "out of bounds"),
        ("(d.affine [[1,0],[1,0]] [0,0]).dimension", "singular"),
        ("d.pdf [1]", "unequal"),
    ] {
        let src = format!(
            "use std::stats::vectors::*\nmy d = multivariate_normal [0,0] [[1,0],[0,1]]\n{call}"
        );
        let r = execute(&src, &mut Vec::new());
        assert!(
            matches!(&r,Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {r:?}"
        );
    }
}

#[test]
fn a_zero_density_gives_negative_infinite_log_likelihood() {
    assert_eq!(
        roots(
            r#"use std::stats::vectors::*
my support x = if x[0] < 0.0: -1.0/0.0 else: -x[0]
my law = vector_model support
my empty: list (list float) = []
law.log_likelihood [[1],[-2]]
law.log_likelihood empty"#
        ),
        ["-inf", "0.0"]
    );
}

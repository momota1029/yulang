use super::{RunError, close, execute};

#[test]
fn cumulative_rules_follow_signed_coordinates_and_reuse_the_last_parabola() {
    close(
        r#"use std::stats::integration::*
use std::stats::methods::*
my x = [0,1,3,4,5,8]
my y = x.map: \v -> v*v
my a = y.cumulative_simpson x
a[0]
a[1]
a[2]
a[5]
y.simpson x
simpson [8,5,4,3,1,0] [64,25,16,9,1,0]
simpson [2] [13]
simpson [4,2] [3,5]
trapezoid [0,1,1,0] [1,1,3,3]
(cumulative_trapezoid [0,2,3] [2,3,5])[2]"#,
        &[
            0.,
            1. / 3.,
            9.,
            512. / 3.,
            512. / 3.,
            -512. / 3.,
            0.,
            -8.,
            -2.,
            9.,
        ],
    );
}

#[test]
fn quadrature_exposes_work_and_does_not_cancel_two_divergent_tails() {
    close(
        r#"use std::stats::methods::*
use std::stats::integration::*
my f x = 1.0/(1.0+x*x)
my g x = x/(1.0+x*x)
my both = f.integrate_real
my odd = g.quadrature 20 1.0e-10 1.0e-10 (-1.0/0.0) (1.0/0.0)
my spent = f.quadrature 1 1.0e-15 0.0 0 10
my step x = if x < 1.0: 3.0 else: 0.5
my parts = integrate_breaks step [-1,1,4]
both.value
f.integrate_positive.value
(f.integrate 1 0).value
if both.converged and not odd.converged and not spent.converged: 1 else: 0
spent.evaluations
odd.intervals
parts.value
parts.evaluations
(integrate (\x -> 1.0/x) 0 0).evaluations"#,
        &[
            std::f64::consts::PI,
            std::f64::consts::FRAC_PI_2,
            -std::f64::consts::FRAC_PI_4,
            1.,
            15.,
            20.,
            7.5,
            30.,
            0.,
        ],
    );
}

#[test]
fn change_of_scale_finds_remote_mass_and_count_limits_are_open_then_closed() {
    close(
        r#"use std::stats::methods::*
use std::stats::laws::*
my d = normal 1234 0.1
my variance = d.expected_value (\x -> (x-1234.0)*(x-1234.0))
if variance.converged: 1 else: 0
variance.value
((normal 0 1).truncated_expectation 6 7 (\x -> 1.0)).value
(poisson 4).truncated_count_expectation 1 2 (\i -> 1.0*i)"#,
        &[1., 0.01, 1., 2.],
    );
}

#[test]
fn reject_bad_grids_budgets_and_nonfinite_callback_results() {
    for (call, reason) in [
        ("trapezoid [] []", "no integration samples"),
        ("simpson [0,2,1] [0,1,2]", "strictly monotone"),
        ("simpson [0,0,1] [0,1,2]", "strictly monotone"),
        ("trapezoid [0,1] [0]", "unequal"),
        ("integrate_breaks f [0,1,1]", "cuts must increase"),
        ("integrate_breaks f [2]", "subdivision"),
        ("quadrature 0 0.1 0.0 f 0 1", "controls"),
        ("quadrature 2 0.0 0.0 f 0 1", "controls"),
        ("integrate f (1.0/0.0) (1.0/0.0)", "integration limit"),
        ("integrate (\\x -> 1.0/x) (-1) 1", "integrand"),
    ] {
        let code = format!("use std::stats::integration::*\nmy f x = x*x\n{call}");
        let result = execute(&code, &mut Vec::new());
        assert!(
            matches!(&result,Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {result:?}"
        );
    }
}

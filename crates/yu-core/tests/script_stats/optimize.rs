use super::{RunError, close, execute};

#[test]
fn scalar_searches_include_endpoints_and_distinguish_a_spent_budget() {
    close(
        r#"use std::stats::optimize::*
my f x = x*x-2.0
my linear x = x
my tiny x = 1.0e-220*(x-1.5)
my huge x = 1.0e220*(x-1.5)
(uniroot f 0 2).root
(uniroot linear 0 4).iterations
(uniroot tiny 1 4).root
(uniroot huge 1 4).root
(minimize_scalar f 1 5).point
(maximize_scalar f 1 5).point
(maximize_scalar f 1 5).value
if (solve_root 1 1.0e-12 f 0 2).converged: 1 else: 0
if (golden_minimize 1 1.0e-12 f 0 2).converged: 1 else: 0"#,
        &[2f64.sqrt(), 0., 1.5, 1.5, 1., 5., 23., 0., 0.],
    );
}

#[test]
fn extrapolation_and_delta_method_propagate_off_diagonal_covariance() {
    close(
        r#"use std::stats::methods::*
my q x = x[0]*x[0]+3.0*x[0]*x[1]+3.0*x[1]*x[1]
my v x = [q x,x[1]/x[0]]
my point = [1,2]
my cov = [[0.2,0.01],[0.01,0.1]]
(point.hessian_at q)[1][0]
(point.hessian_at q)[1][1]
(point.jacobian_at v)[1][0]
(point.delta_method 0.95 q cov).stderr
(point.delta_covariance v cov).vcov[0][1]"#,
        &[3., 6., -2., 37.7f64.sqrt(), -1.92],
    );
}

#[test]
fn bfgs_reports_a_stationary_start_and_a_failed_line_search() {
    close(
        r#"use std::stats::methods::*
my q x = x[0]*x[0]
my gradient x = [2.0*x[0]]
my joint x = (q x,gradient x)
my fit = [1.0].bfgs_joint 50 1.0e-9 joint
fit.point[0]
fit.inverse_hessian[0][0]
fit.iterations
if fit.converged: 1 else: 0
([0.0].bfgs_numeric 5 1.0e-10 q).iterations
my bad x = [-2.0*x[0]]
my failed = [1.0].bfgs 10 1.0e-8 q bad
failed.point[0]
if failed.converged: 1 else: 0"#,
        &[0., 0.5, 1., 1., 0., 1., 0.],
    );
}

#[test]
fn numerical_methods_check_shapes_domains_and_controls() {
    let setup = r#"use std::stats::calculus::*
use std::stats::optimize::*
my f x = x*x
my q x = f x[0]
my g x = [x[0],0.0]
"#;
    for (call, reason) in [
        ("uniroot f 1 2", "not bracketed"),
        ("minimize_scalar f 1 1", "interval"),
        ("uniroot (\\x -> 1.0/x) 0 1", "nonfinite"),
        ("bfgs 1 0.01 q g [1.0]", "unequal"),
        ("bfgs_numeric 0 0.01 q [2.0]", "budget"),
        ("derivative_step 1.0e-90 f 1", "step"),
        ("gradient_at q []", "empty"),
        ("delta_method 0.95 q [1.0] [[1.0,0.0]]", "shape"),
        ("delta_covariance g [1.0] [[-1.0]]", "variance"),
        ("delta_method 0.95 q [1.0,2.0] [[1,0],[1,1]]", "asymmetric"),
    ] {
        let result = execute(&format!("{setup}{call}"), &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {result:?}"
        );
    }
}

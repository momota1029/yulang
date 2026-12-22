"""Analytic derivatives, propagated covariance, scalar searches and smooth optima."""

import numpy as np
from scipy import optimize, stats


def derivative_checks(suite):
    cov = np.array([[1.2, -0.4, 0.1], [-0.4, 0.55, 0.0], [0.1, 0.0, 0.08]])
    for x in ([1.0, 2.0, -1.0], [-3.25, -1.5, 0.25], [5.0, 0.5, 0.0]):
        a, b, c = x
        value = a**3 * b + b * c + 0.25 * c**4
        g = np.array([3 * a * a * b, a**3 + c, b + c**3])
        h = np.array([[6 * a * b, 3 * a * a, 0.0], [3 * a * a, 0.0, 1.0], [0.0, 1.0, 3 * c * c]])
        jac = np.vstack([g, [1 / b, -a / b**2, 0.0], [c, 0.0, a]])
        se = np.sqrt(g @ cov @ g)
        half = stats.norm.ppf(0.975) * se
        suite.run(
            ["::calculus"],
            f"""
my x = {x}
my f a = a*a*a*a
my q x = x[0]*x[0]*x[0]*x[1]+x[1]*x[2]+0.25*f(x[2])
my transform x = [q x,x[0]/x[1],x[0]*x[2]]
my cov = {cov.tolist()}
my single = delta_method 0.95 q x cov
my propagated = delta_covariance transform x cov
""",
            [
                ("derivative_at f x[0]", 4 * a**3),
                ("derivative_step 0.01 f x[0]", 4 * a**3),
                ("gradient_at q x", g),
                ("gradient_step 0.002 q x", g),
                ("hessian_at q x", h),
                ("hessian_step 0.005 q x", h),
                ("jacobian_at transform x", jac),
                ("jacobian_step 0.001 transform x", jac),
                ("single.gradient", g),
                ("single.estimate", value),
                ("single.stderr", se),
                ("single.lower", value - half),
                ("single.upper", value + half),
                ("propagated.estimate", [value, a / b, a * c]),
                ("propagated.vcov", jac @ cov @ jac.T),
                ("propagated.jacobian", jac),
            ],
            atol=2e-8,
            rtol=1e-9,
        )
    # One coefficient is much larger than the others. An absolute step would round away.
    suite.run(
        ["::calculus"],
        """
my a = 1000000000000.0
my quad x = x*x
""",
        [("derivative_at quad a", 2e12)],
    )


def bfgs_checks(suite):
    for start in ([-1.2, 1.0], [2.5, 3.25], [0.0, 0.0]):
        optimum = optimize.minimize(
            optimize.rosen, start, jac=optimize.rosen_der, method="BFGS", tol=1e-11
        )
        checks = []
        for name in ["a", "b", "c"]:
            checks.extend(
                [
                    (f"{name}.point", optimum.x),
                    (f"{name}.value", optimum.fun),
                    (f"{name}.gradient", optimum.jac),
                    (f"if {name}.converged: 1 else: 0", 1),
                ]
            )
        suite.run(
            ["::optimize"],
            f"""
my sq a = a*a
my objective x = 100.0*sq(x[1]-x[0]*x[0])+sq(1.0-x[0])
my grad x =
    my diff = x[1]-x[0]*x[0]
    [2.0*(x[0]-1.0)-400.0*x[0]*diff,200.0*diff]
my both x = (objective x,grad x)
my start = {start}
my a = bfgs 150 1.0e-8 objective grad start
my b = bfgs_numeric 150 1.0e-8 objective start
my c = bfgs_joint 150 1.0e-8 both start
""",
            checks,
            atol=5e-8,
        )
    # Check a nonquadratic likelihood against the score equation and
    # the observed curvature against its analytic information.
    hits, trials = 23, 90
    optimum = optimize.brentq(lambda p: hits - trials * p, 0, 1)
    logit = np.log(optimum / (1 - optimum))
    suite.run(
        ["::optimize", "::calculus", "::numeric"],
        f"""
my loss x = {trials}.0*log1p(exponential(x[0]))-{hits}.0*x[0]
my result = bfgs_numeric 100 1.0e-9 loss [0.0]
my score p = {hits}.0-{trials}.0*p
""",
        [
            ("result.point", [logit]),
            ("result.value", trials * np.logaddexp(logit, 0) - hits * logit),
            ("hessian_at loss result.point", [[trials * optimum * (1 - optimum)]]),
            ("(uniroot score 0 1).root", optimum),
        ],
        rtol=1e-8,
    )


def r_optimizer(suite):
    root, minimum, maximum = suite.r_values(
        [
            "uniroot(function(x)x^3-6,c(0,8),tol=1e-14)$root",
            "optimize(function(x)(x-0.4)^2+x^4,c(-1,2),tol=1e-14)$minimum",
            "optimize(function(x)x*(1-x)^4,c(0,1),maximum=TRUE,tol=1e-14)$maximum",
        ]
    )
    suite.run(
        ["::optimize"],
        """
my cubed x = x*x*x-6.0
my cost x = (x-0.4)*(x-0.4)+x*x*x*x
my like x = x*(1.0-x)*(1.0-x)*(1.0-x)*(1.0-x)
""",
        [
            ("(uniroot cubed 0 8).root", root),
            ("(minimize_scalar cost (-1.0) 2).point", minimum),
            ("(maximize_scalar like 0 1).point", maximum),
        ],
        atol=1e-8,
    )

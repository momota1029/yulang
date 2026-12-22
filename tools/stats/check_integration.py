"""Scalar integration with SciPy and R, including uneven data and remote probability mass."""

import numpy as np
from scipy import integrate, stats


def numerical_integration(suite):
    rng = np.random.default_rng(2013)
    for n in (1, 2, 3, 4, 5, 16, 17, 50):
        x = np.cumsum(rng.uniform(0.2, 2.8, size=n))
        y = rng.normal(size=n)
        trap = integrate.cumulative_trapezoid(y, x, initial=0) if n > 1 else np.zeros(1)
        simp = integrate.cumulative_simpson(y, x=x, initial=0) if n > 1 else np.zeros(1)
        suite.run(
            ["::methods"],
            f"""
my x = {x.tolist()}
my y = {y.tolist()}
my decreasing = {(-x).tolist()}
""",
            [
                ("y.trapezoid x", trap[-1]),
                ("y.cumulative_trapezoid x", trap),
                ("y.simpson x", simp[-1]),
                ("y.cumulative_simpson x", simp),
                ("y.cumulative_simpson decreasing", -simp),
            ],
            atol=2e-12,
        )
    # Exact moments through degree 23 with the 15-point Kronrod rule.
    powers = np.arange(24)
    suite.run(
        ["::integration"],
        """
my moment k =
    my power x = (0..<k).fold 1.0 (\\v _ -> x*v)
    (quadrature 1 1.0e-15 1.0e-15 power (-1.0) 1.0).value
""",
        [(f"moment {degree}", 0.0 if degree % 2 else 2.0 / (degree + 1)) for degree in powers],
        rtol=0,
        atol=2e-15,
    )
    suite.run(
        ["::methods", "::numeric", "::dist"],
        """
my cauchy x = 1.0/(1.0+x*x)
my normal_pdf = dnorm 3 4
my step x = if x < 0.75: 2.0 else: -1.0
my cuts = [-2.0,0.75,3.0]
my full = cauchy.integrate_real
my one = cauchy.integrate_positive
my reverse = normal_pdf.integrate 8 (-3)
my finite = normal_pdf.integrate (-3) 8
my special = cuts.integrate_breaks step
my small = cauchy.quadrature 1 1.0e-15 0.0 0 10
""",
        [
            ("full.value", integrate.quad(lambda x: 1 / (1 + x * x), -np.inf, np.inf)[0]),
            ("one.value", np.pi / 2),
            ("finite.value", stats.norm(3, 4).cdf(8) - stats.norm(3, 4).cdf(-3)),
            ("reverse.value", -integrate.quad(stats.norm(3, 4).pdf, -3, 8)[0]),
            ("(normal_pdf.integrate (-1.0/0.0) 5).value", stats.norm(3, 4).cdf(5)),
            ("(normal_pdf.integrate 5 (1.0/0.0)).value", stats.norm(3, 4).sf(5)),
            ("special.value", 3.25),
            ("special.evaluations", 30),
            ("small.intervals", 1),
            ("if small.converged: 1 else: 0", 0),
            ("if full.converged and one.converged: 1 else: 0", 1),
            ("if full.abs_error > 0.0 and full.abs_error < 4.0e-10: 1 else: 0", 1),
            ("full.evaluations-15*(2*full.intervals-2)", 0),
        ],
        atol=3e-10,
    )
    expectation_cases(suite)


def expectation_cases(suite):
    refs = stats.poisson(4).expect(lambda k: k * k, lb=2, ub=8, conditional=True)
    suite.run(
        ["::methods", "::laws"],
        """
my law = normal 1234 0.1
my squared x = x*x
my centered x = squared(x-1234.0)
my moments = law.expected_value centered
my z = normal 0 1
my upper = z.truncated_expectation 6 7 squared
my beta_law = beta_dist 3 5
my counts = poisson 4
my quadratic j = 1.0*j*j
""",
        [
            ("moments.value", 0.01),
            ("if moments.converged: 1 else: 0", 1),
            ("upper.value", stats.truncnorm(6, 7).moment(2)),
            ("(beta_law.truncated_expectation 0 1 squared).value", stats.beta(3, 5).moment(2)),
            ("((normal 10 1).expected_value squared).value", 101.0),
            ("counts.truncated_count_expectation 1 8 quadratic", refs),
        ],
        rtol=3e-10,
        atol=1e-10,
    )


def r_quadrature(suite):
    refs = suite.r_values(
        [
            "integrate(function(x)x^(-0.5),0,1,rel.tol=1e-10)$value",
            "integrate(function(x)x^2*dnorm(x),-Inf,Inf,rel.tol=1e-10)$value",
            "integrate(function(x)exp(-x),0,Inf,rel.tol=1e-10)$value",
        ]
    )
    suite.run(
        ["::methods", "::dist", "::numeric"],
        """
my singular x = 1.0/root(x)
my normal_second x = x*x*dnorm(0,1,x)
my decreasing x = exponential (-x)
""",
        [
            ("(singular.integrate 0 1).value", refs[0]),
            ("normal_second.integrate_real.value", refs[1]),
            ("decreasing.integrate_positive.value", refs[2]),
        ],
        atol=5e-10,
    )

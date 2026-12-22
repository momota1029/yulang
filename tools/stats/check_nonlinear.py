"""Damped QR solutions and first-order inference against SciPy and R."""

import numpy as np
from scipy import optimize, stats


def _sample():
    rng = np.random.default_rng(291)
    time = np.linspace(0.1, 16, 35)
    z = rng.normal(size=len(time))
    w = rng.uniform(0.25, 3.0, size=len(time))
    x = np.column_stack([time, z])
    y = _curve(x, 15, 1.75, -0.8) + rng.normal(size=len(x)) * 0.5 / np.sqrt(w)
    return x, y, w


def _curve(x, a, b, c):
    return a * x[:, 0] / (b + x[:, 0]) + c * x[:, 1]


def _jacobian(x, a, b, c):
    t = x[:, 0]
    return np.column_stack([t / (t + b), -a * t / (t + b) ** 2, x[:, 1]])


def _setup(x, y, w, weighted, analytic):
    name = ("weighted_" if weighted else "") + "nls" + ("_gradient" if analytic else "")
    return f"""
my x = {x.tolist()}
my y = {y.tolist()}
my weights = {w.tolist()}
my f b row = b[0]*row[0]/(b[1]+row[0])+b[2]*row[1]
my jac b row =
    my den = b[1]+row[0]
    [row[0]/den,-b[0]*row[0]/(den*den),row[1]]
my m = x.{name} 100 {"weights" if weighted else ""} [10.0,0.75,0.0] f {"jac" if analytic else ""} y
"""


def nonlinear_models(suite):
    x, y, weights = _sample()
    n = len(x)
    df = n - 3
    test = np.array([[1.0, 0.5], [4.0, -1.5], [20.0, 1.0]])
    new_weights = np.array([0.75, 1.0, 3.0])
    for weighted in [True, False]:
        w = weights if weighted else np.ones(n)
        b, _ = optimize.curve_fit(
            _curve,
            x,
            y,
            p0=[10, 0.75, 0],
            jac=_jacobian,
            sigma=1 / np.sqrt(w),
            xtol=1e-13,
            ftol=1e-13,
            gtol=1e-13,
        )
        fitted = _curve(x, *b)
        rss = w @ (y - fitted) ** 2
        var = rss / df
        jac = _jacobian(x, *b)
        cov = var * np.linalg.inv(jac.T @ (w[:, None] * jac))
        jac_new = _jacobian(test, *b)
        point = _curve(test, *b)
        uncertainty = np.diag(jac_new @ cov @ jac_new.T)
        ll = 0.5 * (np.sum(np.log(w)) - n * (np.log(2 * np.pi * rss / n) + 1))
        for analytic in [True, False]:
            program = (
                _setup(x, y, w, weighted, analytic)
                + f"""
my rows = {test.tolist()}
my ci = m.mean_interval 0.95 rows
my pi = m.prediction_interval 0.95 rows
my wi = m.weighted_interval 0.95 {new_weights.tolist()} rows
"""
            )
            cases = [
                ("if m.converged: 1 else: 0", 1),
                ("m.coefficients", b),
                ("m.estimates.stderr", np.sqrt(np.diag(cov))),
                ("m.vcov", cov),
                ("m.df", df),
                ("m.sigma", np.sqrt(var)),
                ("m.rss", rss),
                ("m.maximized_loglik", ll),
                ("m.aic", 8 - 2 * ll),
                ("m.bic", 4 * np.log(n) - 2 * ll),
                ("m.fitted", fitted),
                ("m.fitted_pairs.residuals", y - fitted),
                ("m.predict rows", point),
                ("m.curve.sensitivity rows[1]", jac_new[1]),
            ]
            for label, extra in [("ci", 0.0), ("pi", var), ("wi", var / new_weights)]:
                se = np.sqrt(uncertainty + extra)
                half = stats.t.ppf(0.975, df) * se
                cases.extend(
                    [
                        (label + ".estimate", point),
                        (label + ".stderr", se),
                        (label + ".lower", point - half),
                        (label + ".upper", point + half),
                    ]
                )
            suite.run(["::methods"], program, cases, atol=2e-7, rtol=2e-7)
    # Scaling all weights leaves the solution and the mean response uncertainty invariant.
    for factor in (1e-34, 1e20):
        program = (
            _setup(x, y, weights * factor, True, True)
            + """
my ref = x.weighted_nls 100 """
            + str(weights.tolist())
            + """ [10,0.75,0] f y
"""
        )
        suite.run(
            ["::methods"],
            program,
            [
                (
                    "m.coefficients",
                    optimize.curve_fit(
                        _curve,
                        x,
                        y,
                        p0=[10, 0.75, 0],
                        sigma=1 / np.sqrt(weights),
                        jac=_jacobian,
                        ftol=1e-13,
                    )[0],
                ),
                ("m.sigma/ref.sigma", np.sqrt(factor)),
                ("m.vcov[0][0]/ref.vcov[0][0]", 1.0),
                ("m.aic-ref.aic", 0.0),
            ],
            atol=5e-7,
            rtol=3e-7,
        )
    # With a nonlinear exponential model the two-parameter Jacobian at
    # the initial zero amplitude is singular. Damping must permit a first step.
    t = np.linspace(0.0, 2.0, 25)
    y = 3 * np.exp(-1.7 * t) + np.sin(8 * t) * 0.02
    par, _ = optimize.curve_fit(lambda t, a, b: a * np.exp(-b * t), t, y, p0=[0, 0.5], ftol=1e-13)
    suite.run(
        ["::methods", "::numeric"],
        f"""
my x = {t[:, None].tolist()}
my y = {y.tolist()}
my f b row = b[0]*exponential(-b[1]*row[0])
my m = x.nls 80 [0,0.5] f y
""",
        [("if m.converged: 1 else: 0", 1), ("m.coefficients", par)],
        atol=2e-7,
    )


def r_nonlinear(suite):
    x, y, w = _sample()

    def vec(v):
        return "c(" + ",".join(map(str, v)) + ")"

    ref = np.array(
        suite.r_values(
            [
                f"""local({{
        d=data.frame(y={vec(y)},t={vec(x[:, 0])},z={vec(x[:, 1])},w={vec(w)})
        m=nls(y~a*t/(b+t)+c*z,d,start=list(a=10,b=0.75,c=0),weights=w,
              control=nls.control(tol=1e-8))
        c(coef(m),vcov(m),sigma(m),logLik(m),AIC(m),fitted(m))
    }})"""
            ]
        )
    )
    suite.run(
        ["::methods"],
        _setup(x, y, w, True, False),
        [
            ("m.coefficients", ref[:3]),
            ("m.vcov", ref[3:12].reshape(3, 3)),
            ("m.sigma", ref[12]),
            ("m.maximized_loglik", ref[13]),
            ("m.aic", ref[14]),
            ("m.fitted", ref[15:]),
        ],
        atol=2e-6,
        rtol=2e-6,
    )

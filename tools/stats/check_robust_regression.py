"""M-estimation and quantiles with independent primal and dual checks."""

import numpy as np
from scipy import optimize, special


def _data():
    rng = np.random.default_rng(843)
    x = rng.normal(size=(45, 2))
    y = x @ [0.4, -1.9] + 2 + rng.normal(size=len(x))
    y[[0, 30]] += [80, -53]
    return x, y


def _program(x, y):
    return f"""
my x = {x.tolist()}
my y = {y.tolist()}
"""


def _linear_program(a, y, q):
    n, p = a.shape
    lp = optimize.linprog(
        np.r_[np.zeros(p), np.full(n, q), np.full(n, 1 - q)],
        A_eq=np.column_stack([a, np.eye(n), -np.eye(n)]),
        b_eq=y,
        bounds=[(None, None)] * p + [(0, None)] * (2 * n),
        method="highs",
    )
    assert lp.success
    return lp.x[:p], lp.fun / n


def robust_models(suite):
    errors = np.array([-8.0, -2.0, -1.0, 0.0, 1.0, 2.0, 5.0])
    suite.run(
        ["::methods"],
        f"""
my e = {errors.tolist()}
my fitted = e.map: \\x -> 0.0
""",
        [
            ("e.huber_weights 2", 2 / np.maximum(np.abs(errors), 2)),
            ("e.bisquare_weights 2", np.maximum(0, 1 - (errors / 2) ** 2) ** 2),
            ("e.huber_loss 2 fitted", special.huber(2, errors).mean()),
            ("e.pinball_loss 0.35 fitted", np.maximum(0.35 * errors, -0.65 * errors).mean()),
        ],
    )
    for seed in [0, 2, 5]:
        rng = np.random.default_rng(seed)
        x = rng.normal(size=(35, 3))
        y = x @ [0.2, 3, 1.5] + rng.normal(size=len(x))
        if seed == 2:
            y = x @ [0.2, 3, 1.5]
        if seed == 5:
            y[0] = 1e8
        a = np.column_stack([np.ones(len(x)), x])
        for q in [0.025, 0.25, 0.5, 0.9, 0.9999]:
            b, loss = _linear_program(a, y, q)
            prog = (
                _program(x, y)
                + f"""
my m = x.quantile_fit 80 {q} y
my d = m.dual
my check = x.map: \\row -> [1.0]+row
my pred = m.predict x
"""
            )
            suite.run(
                ["::methods", ""],
                prog,
                [
                    ("if m.converged: 1 else: 0", 1),
                    ("m.coefficients", b),
                    ("pred", a @ b),
                    ("m.fitted_pairs.residuals", y - a @ b),
                    ("m.loss", loss),
                    ("m.score x y", loss),
                    ("if m.gap < 1.0e-7 and m.feasibility < 1.0e-10: 1 else: 0", 1),
                    ("check.transpose.matvec d", np.zeros(a.shape[1])),
                    (
                        f"if maximum(d) > {q}+1.0e-12 or minimum(d) < {q}-1.000000000001: 0 else: 1",
                        1,
                    ),
                    ("mean ((0..<(builtin::length d)).fold [] (\\out i -> out+[y[i]*d[i]]))", loss),
                ],
                atol=3e-6 if seed == 5 else 1e-8,
                rtol=2e-9,
            )
    # A non-unique intercept: check the optimal loss, not a solver-specific tie choice.
    suite.run(
        ["::methods"],
        """
my x = [[],[],[],[]]
my y = [1,2,7,8]
my m = x.median_fit 60 y
""",
        [("m.loss", 1.5), ("if m.coefficients[0] < 2.0 or m.coefficients[0] > 7.0: 0 else: 1", 1)],
    )


def statsmodels_robust(suite):
    from statsmodels.robust.norms import HuberT, TukeyBiweight
    from statsmodels.robust.robust_linear_model import RLM

    x, y = _data()
    a = np.column_stack([np.ones(len(x)), x])
    for fn, norm in [
        ("huber_fit 150", HuberT()),
        ("bisquare_fit 150", TukeyBiweight()),
        ("huber_regression 150 1.7", HuberT(1.7)),
        ("bisquare_regression 150 3.9", TukeyBiweight(3.9)),
    ]:
        ref = RLM(y, a, M=norm).fit(conv="coefs", tol=1e-11, cov="H1", maxiter=150)
        suite.run(
            ["::methods"],
            _program(x, y) + f"my m = x.{fn} y\n",
            [
                ("if m.converged: 1 else: 0", 1),
                ("m.coefficients", ref.params),
                ("m.estimates.stderr", ref.bse),
                ("m.vcov", ref.cov_params()),
                ("m.scale", ref.scale),
                ("m.weights", ref.weights),
                ("m.fitted", ref.fittedvalues),
                ("m.fitted_pairs.residuals", ref.resid),
                ("m.predict x", ref.fittedvalues),
            ],
            rtol=2e-8,
            atol=2e-9,
        )


def sklearn_quantiles(suite):
    from sklearn.linear_model import QuantileRegressor
    from sklearn.metrics import mean_pinball_loss

    x, y = _data()
    for q in (0.1, 0.5, 0.9):
        ref = QuantileRegressor(quantile=q, alpha=0, solver="highs").fit(x, y)
        fitted = ref.predict(x)
        suite.run(
            ["::methods"],
            _program(x, y) + f"my m = x.quantile_fit 80 {q} y\n",
            [
                ("m.coefficients", np.r_[ref.intercept_, ref.coef_]),
                ("m.fitted", fitted),
                ("m.loss", mean_pinball_loss(y, fitted, alpha=q)),
            ],
            atol=2e-8,
        )


def r_robust_regression(suite):
    x, y = _data()

    def vec(col):
        return "c(" + ",".join(map(str, col)) + ")"

    # MASS normalizes median absolute residuals by 0.6745.
    for method, psi in [("huber", "psi.huber"), ("bisquare", "psi.bisquare")]:
        values = suite.r_values(
            [
                f"""local({{
            library(MASS)
            data=data.frame(y={vec(y)},a={vec(x[:, 0])},b={vec(x[:, 1])})
            m=rlm(y~a+b,data,psi={psi},init="ls",maxit=150,acc=1e-11)
            c(coef(m),m$s,fitted(m))
        }})"""
            ]
        )
        suite.run(
            ["::methods"],
            _program(x, y) + f"my m = x.{method}_fit 150 y\n",
            [("m.coefficients", values[:3]), ("m.scale", values[3]), ("m.fitted", values[4:])],
            rtol=4e-5,
            atol=1e-5,
        )

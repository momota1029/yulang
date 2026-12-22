"""Crossed contrasts, OLS and reusable model reports."""

import numpy as np
from scipy import stats


def design_matrices(suite):
    rng = np.random.default_rng(911)
    x = rng.normal(size=(42, 2))
    code = rng.integers(0, 3, size=len(x))
    z = np.array([[1, 0], [0, 1], [-1, -1]])[code]
    products = np.einsum("ij,ik->ikj", x, z).reshape(len(x), -1)
    a = np.column_stack((np.ones(len(x)), x, z, products))
    y = a @ rng.normal(size=a.shape[1]) + rng.normal(size=len(x))
    b, _, _, _ = np.linalg.lstsq(a, y, rcond=None)
    residuals = y - a @ b
    df = len(y) - len(b)
    se = np.sqrt(np.diag(np.linalg.inv(a.T @ a)) * (residuals @ residuals / df))
    setup = f"""
my x = {x.tolist()}
my y = {y.tolist()}
my z = {code.tolist()}.contrast_rows (sum_contrasts 3)
my rows = x.cross_features z
my m = rows.lm y
my b = m.as_estimates
my t = b.student_table 0.95 (1.0*m.df)
my w = b.wald_table 0.9
my v = (m.as_fitted y).fitted_pairs
"""
    suite.run(
        ["::design", "::methods"],
        setup,
        [
            ("x.interaction_block z", products),
            ("x.bind_features z", a[:, 1:5]),
            ("rows", a[:, 1:]),
            ("z", z),
            ("b.estimates.estimate", b),
            ("t.stderr", se),
            ("t.p_value", 2 * stats.t.sf(abs(b / se), df)),
            ("t.lower", b - stats.t.ppf(0.975, df) * se),
            ("w.upper", b + stats.norm.ppf(0.95) * se),
            ("w.p_value", 2 * stats.norm.sf(abs(b / se))),
            ("v.fitted", a @ b),
            ("v.observed", y),
            ("v.residuals", residuals),
        ],
    )


def r_design(suite):
    contrasts = suite.r_values(["contr.treatment(4,base=3)", "contr.sum(4)", "contr.helmert(4)"])
    cases = []
    for name, expected in zip(
        ["treatment_contrasts 2", "sum_contrasts", "helmert_contrasts"],
        np.reshape(contrasts, (3, 3, 4)),
    ):
        cases.append((f"{name} 4", expected.T))
    ref = suite.r_values(
        [
            """local({
            x=rep(0:3,2)
            g=factor(rep(0:1,each=4))
            fit=lm(c(1,2,4,4,2,4,5,9)~x*g)
            test=data.frame(x=c(4,5),g=factor(c(1,1)))
            c(coef(fit),predict(fit,test,interval="prediction"))
            })"""
        ]
    )
    cases += [
        ("fit.coefficients", ref[:4]),
        ("p.estimate", ref[4:6]),
        ("p.lower", ref[6:8]),
        ("p.upper", ref[8:]),
    ]
    suite.run(
        ["::design", "::methods"],
        """
my x = [[0],[1],[2],[3],[0],[1],[2],[3]]
my code = treatment_contrasts 0 2
my g = [0,0,0,0,1,1,1,1].contrast_rows code
my fit = (x.cross_features g).lm [1,2,4,4,2,4,5,9]
my p = fit.prediction_interval 0.95 ([[4],[5]].cross_features ([1,1].contrast_rows code))
""",
        cases,
    )

"""Unbalanced fixed effects against a full set of indicators and PanelOLS."""

import numpy as np
from scipy.stats import f, t


def _panel(case):
    rng = np.random.default_rng(702 + case)
    i, j = np.indices((11, 7)).reshape(2, -1)
    if case == 0:
        keep = np.ones_like(i, bool)
    elif case == 1:
        keep = (i == 0) | (j == 0) | (rng.random(len(i)) < 0.68)
    else:
        # Two disjoint incidence graphs with repeated observations.
        keep = (i < 6) == (j < 4)
    i, j = i[keep], j[keep]
    if case == 2:
        i, j = np.r_[i, i[:6]], np.r_[j, j[:6]]
    n = len(i)
    order = rng.permutation(n)
    i, j = i[order], j[order]
    x = rng.normal(size=(n, 2))
    y = (
        7
        + x @ [0.65, -1.2]
        + rng.normal(size=11)[i]
        + rng.normal(size=7)[j]
        + rng.normal(scale=0.7 + 0.015 * i)
    )
    return x, y, i, j


def _setup(x, y, i, j, two):
    call = "two_way_fixed_effects ids periods" if two else "fixed_effects ids"
    return f"""
my x = {x.tolist()}
my y = {y.tolist()}
my ids = {(i * 31 - 100).tolist()}
my periods = {(j * 9 + 1).tolist()}
my m = {call} x y
"""


def _cluster(scores, keys, df):
    _, k = np.unique(keys, return_inverse=True)
    groups = np.eye(k.max() + 1)[k]
    g = groups.shape[1]
    sums = groups.T @ scores
    return (sums.T @ sums) * g / (g - 1) * (len(keys) - 1) / df


def panel_indicators(suite):
    for case in range(3):
        x, y, i, j = _panel(case)
        n, p = x.shape
        for two in [False, True]:
            unit = np.eye(i.max() + 1)[i]
            time = np.eye(j.max() + 1)[j]
            d = np.column_stack([unit, time]) if two else unit
            design = np.column_stack([x, d])
            full = np.linalg.pinv(design)
            coefficients = full @ y
            fitted = design @ coefficients
            residuals = y - fitted
            df = n - np.linalg.matrix_rank(design)
            rank = n - df - p
            sse = residuals @ residuals
            sigma = np.sqrt(sse / df)
            cov = (full[:p] @ full[:p].T) * sigma**2
            se = np.sqrt(cov.diagonal())
            scores = full[:p].T * residuals[:, None]
            one = _cluster(scores, i, df)
            twoway = one + _cluster(scores, j, df) - _cluster(scores, 10 * i + j, df)
            within = np.eye(n) - d @ np.linalg.pinv(d)
            wx, wy = within @ x, within @ y
            pool = np.column_stack([np.ones(n), x])
            pooled_ss = np.linalg.lstsq(pool, y, rcond=None)[1].item()
            test = (pooled_ss - sse) / (rank - 1) / sigma**2
            loglike = -n / 2 * (1 + np.log(2 * np.pi * sse / n))
            setup = (
                _setup(x, y, i, j, two)
                + """
my groups = m.cluster ids
my both = m.two_way_cluster ids periods
my c = m.cluster_table 0.95 ids
my test = m.poolability x
"""
            )
            cases = [
                ("m.coefficients", coefficients[:p]),
                ("m.stderr", se),
                ("m.df", df),
                ("m.absorbed", rank),
                ("m.fitted", fitted),
                ("m.residuals", residuals),
                ("m.design", wx),
                ("m.within_response", wy),
                ("m.summary.within_r_squared", 1 - sse / (wy @ wy)),
                ("m.sigma", sigma),
                ("m.vcov", cov),
                ("m.hc0", scores.T @ scores),
                ("m.hc1", (scores.T @ scores) * n / df),
                ("groups.vcov", one),
                ("both.vcov", twoway),
                ("both.intersections", len(np.unique(10 * i + j))),
                ("c.stderr", np.sqrt(one.diagonal())),
                ("c.lower", coefficients[:p] - t.ppf(0.975, i.max()) * np.sqrt(one.diagonal())),
                ("test.statistic", test),
                ("test.p_value", f.sf(test, rank - 1, df)),
                ("aic m", 2 * (p + rank + 1 - loglike)),
                ("m.predict_panel ids periods x" if two else "m.predict_fixed ids x", fitted),
            ]
            if two:
                cases.extend(
                    [("two_way_demean ids periods y", wy), ("two_way_within ids periods x", wx)]
                )
            else:
                cases.extend([("demean ids y", wy), ("within_rows ids x", wx)])
            if np.all(np.diag(twoway) > 0):
                cases.append(
                    ("(m.two_way_table 0.95 ids periods).stderr", np.sqrt(twoway.diagonal()))
                )
            suite.run(["::panel", "::fitting"], setup, cases, rtol=1e-8, atol=8e-11)


def linearmodels_panel(suite):
    import pandas as pd
    from linearmodels.panel import PanelOLS

    x, y, i, j = _panel(1)
    index = pd.MultiIndex.from_arrays([i, j])
    for two in (False, True):
        model = PanelOLS(
            pd.Series(y, index=index),
            pd.DataFrame(x, index=index),
            entity_effects=True,
            time_effects=two,
        )
        ref = model.fit()
        suite.run(
            ["::panel"],
            _setup(x, y, i, j, two),
            [
                ("m.coefficients", ref.params),
                ("m.stderr", ref.std_errors),
                ("m.df", ref.df_resid),
                ("m.residuals", ref.resids),
                ("m.vcov", ref.cov),
                ("m.summary.within_r_squared", ref.rsquared),
                ("(m.poolability x).statistic", ref.f_pooled.stat),
                ("(m.poolability x).p_value", ref.f_pooled.pval),
            ],
        )


def statsmodels_panel(suite):
    import statsmodels.api as sm
    from statsmodels.stats.sandwich_covariance import cov_cluster_2groups

    x, y, i, j = _panel(1)
    design = np.column_stack([x, np.eye(i.max() + 1)[i], np.eye(j.max() + 1)[j, 1:]])
    fit = sm.OLS(y, design).fit()
    both, first, second = cov_cluster_2groups(fit, i, j)
    suite.run(
        ["::panel"],
        _setup(x, y, i, j, True),
        [
            ("m.hc0", fit.cov_HC0[:2, :2]),
            ("m.hc1", fit.cov_HC1[:2, :2]),
            ("(m.cluster ids).vcov", first[:2, :2]),
            ("(m.cluster periods).vcov", second[:2, :2]),
            ("(m.two_way_cluster ids periods).vcov", both[:2, :2]),
        ],
    )

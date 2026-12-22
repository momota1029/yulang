"""2SLS, projected scores, and tests with one or more endogenous variables."""

import json

import numpy as np
from scipy import stats


def samples():
    rng = np.random.default_rng(574)
    n = 48
    for c, k, q in [(0, 1, 1), (1, 1, 2), (2, 2, 4)]:
        controls = rng.normal(size=(n, c))
        w = np.column_stack([np.ones(n), controls])
        z = rng.normal(size=(n, q))
        common = rng.normal(size=n)
        d = z[:, :k] + w @ rng.normal(size=(c + 1, k))
        d += rng.normal(size=(n, k)) + common[:, None]
        x = np.column_stack([w, d])
        y = x @ rng.normal(size=x.shape[1]) + common + rng.normal(size=n) * abs(z[:, 0])
        yield w, d, z, y


def setup(w, d, z, y):
    return f"""
my w = {w[:, 1:].tolist()}
my d = {d.tolist()}
my z = {z.tolist()}
my y = {y.tolist()}
my m = iv_fit w d z y
"""


def projection(x, y):
    return x @ np.linalg.lstsq(x, y, rcond=None)[0]


def instrument_models(suite):
    for w, d, z, y in samples():
        n, k = d.shape
        q = z.shape[1]
        x = np.column_stack([w, d])
        all_z = np.column_stack([w, z])
        df = n - x.shape[1]
        projected = projection(all_z, x)
        partial = projection(all_z, d) - projection(w, d)
        errors = d - projection(all_z, d)
        partial_r2 = (partial**2).sum(axis=0) / ((d - projection(w, d)) ** 2).sum(axis=0)
        first_df = n - all_z.shape[1]
        first_f = partial_r2 / (1 - partial_r2) * first_df / q
        # Direct moment equations. Use the observed x in the residuals.
        bread = np.linalg.inv(projected.T @ x)
        beta = bread @ projected.T @ y
        residual = y - x @ beta
        sigma = np.linalg.norm(residual) / np.sqrt(df)
        classical = sigma**2 * bread
        scores = (projected * residual[:, None]) @ bread.T
        hc0 = scores.T @ scores
        hc1 = hc0 * n / df
        groups = scores.reshape(8, 6, -1).sum(axis=1)
        cluster = groups.T @ groups * 8 / 7 * (n - 1) / df
        hac = hc0.copy()
        for j in range(1, 4):
            gamma = scores[j:].T @ scores[:-j]
            hac += (1 - j / 4) * (gamma + gamma.T)
        labels = [f"g{i // 6}" for i in range(n)]
        null = np.arange(1, k + 1)
        adjusted = y - d @ null
        restricted = np.linalg.norm(adjusted - projection(w, adjusted)) ** 2
        unrestricted = np.linalg.norm(adjusted - projection(all_z, adjusted)) ** 2
        ar = (restricted - unrestricted) / unrestricted * first_df / q
        exog_test = np.column_stack([x, errors])
        err1 = np.linalg.norm(y - projection(x, y)) ** 2
        err2 = np.linalg.norm(y - projection(exog_test, y)) ** 2
        wu = (err1 - err2) / err2 * (df - k) / k
        cases = [
            ("m.coefficients", beta),
            ("m.residuals", residual),
            ("m.fitted", x @ beta),
            ("m.first_residuals", errors),
            ("m.first_coefficients", np.linalg.lstsq(all_z, d, rcond=None)[0].T),
            ("m.partial_r_squared", partial_r2),
            ("m.first_f", first_f),
            ("m.first_p", stats.f.sf(first_f, q, first_df)),
            ("m.df", df),
            ("m.first_df", first_df),
            ("m.sigma", sigma),
            ("m.vcov", classical),
            ("m.stderr", np.sqrt(classical.diagonal())),
            ("m.hc0", hc0),
            ("m.hc1", hc1),
            ("m.hac 3", hac),
            ("(m.cluster_covariance keys).vcov", cluster),
            ("(m.robust_report 0.9).stderr", np.sqrt(hc1.diagonal())),
            ("(m.table 0.9).lower", beta - stats.t.ppf(0.95, df) * np.sqrt(classical.diagonal())),
            ("(m.anderson_rubin null).statistic", ar),
            ("(m.anderson_rubin null).p_value", stats.f.sf(ar, q, first_df)),
            ("m.wu_hausman.statistic", wu),
            ("m.wu_hausman.p_value", stats.f.sf(wu, k, df - k)),
        ]
        if q > k:
            sargan = n * np.linalg.norm(projection(all_z, residual)) ** 2 / (residual @ residual)
            cases.extend(
                [
                    ("m.sargan.statistic", sargan),
                    ("m.sargan.p_value", stats.chi2.sf(sargan, q - k)),
                ]
            )
        suite.run(
            ["::iv"],
            setup(w, d, z, y) + f"my keys = {json.dumps(labels)}\nmy null = {null.tolist()}\n",
            cases,
            atol=3e-11,
        )


def linearmodels_iv(suite):
    from linearmodels.iv import IV2SLS

    for w, d, z, y in samples():
        model = IV2SLS(y, w, d, z)
        fit = model.fit(cov_type="unadjusted", debiased=True)
        diagnostics = fit.first_stage.diagnostics
        wu = fit.wu_hausman()
        cases = [
            ("m.coefficients", fit.params.to_numpy()),
            ("m.residuals", fit.resids.to_numpy()),
            ("m.vcov", fit.cov.to_numpy()),
            ("m.hc1", model.fit(cov_type="robust", debiased=True).cov.to_numpy()),
            ("m.hc0", model.fit(cov_type="robust", debiased=False).cov.to_numpy()),
            (
                "m.hac 3",
                model.fit(cov_type="kernel", kernel="bartlett", bandwidth=3).cov.to_numpy(),
            ),
            ("m.first_f", diagnostics["f.stat"].to_numpy()),
            ("m.partial_r_squared", diagnostics["partial.rsquared"].to_numpy()),
            ("m.wu_hausman.statistic", wu.stat),
            ("m.wu_hausman.p_value", wu.pval),
        ]
        if z.shape[1] > d.shape[1]:
            cases.append(("m.sargan.statistic", fit.sargan.stat))
        suite.run(["::iv"], setup(w, d, z, y), cases, atol=2e-10)

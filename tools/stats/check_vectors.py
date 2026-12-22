"""Multivariate density, marginal, conditional and simulation checks."""

import math

import numpy as np
from scipy import stats


def vector_laws(suite):
    rng = np.random.default_rng(423)
    for p in (2, 4, 7):
        center = rng.normal(size=p)
        b = rng.normal(size=(p, p))
        scale = b @ b.T + 0.15 * np.eye(p)
        check = rng.normal(size=(5, p))
        obs = np.arange(p - 1, -1, -2)
        free = np.setdiff1d(np.arange(p), obs)
        fixed = rng.normal(size=len(obs))
        fixed_rows = check.copy()
        fixed_rows[:, obs] = fixed
        a = scale[np.ix_(obs, obs)]
        cross = scale[np.ix_(free, obs)]
        coeff = np.linalg.solve(a, cross.T).T
        mu = center[free] + coeff @ (fixed - center[obs])
        schur = scale[np.ix_(free, free)] - coeff @ cross.T
        direction = rng.normal(size=(2, p))
        offset = rng.normal(size=2)
        for df in (0, 1.5, 13):

            def reference(mu, s, df=df):
                return stats.multivariate_t(mu, s, df) if df else stats.multivariate_normal(mu, s)

            base = reference(center, scale)
            marginal = reference(center[obs], a)
            affine = reference(direction @ center + offset, direction @ scale @ direction.T)
            shape = schur
            if df:
                z = fixed - center[obs]
                shape = schur * (df + z @ np.linalg.solve(a, z)) / (df + len(obs))
            law = f"multivariate_t {df}" if df else "multivariate_normal"
            setup = f"""
my mu = {center.tolist()}
my s = {scale.tolist()}
my law = {law} mu s
my rows = {check.tolist()}
my sub = law.marginal {obs.tolist()}
my conditional = law.conditional {obs.tolist()} {fixed.tolist()}
my unobserved = {check[:, free].tolist()}
my linear = law.affine {direction.tolist()} {offset.tolist()}
"""
            cases = [
                ("law.dimension", p),
                ("law.pdf rows[0]", base.pdf(check[0])),
                ("law.logpdf rows[2]", base.logpdf(check[2])),
                ("sub.location", center[obs]),
                ("sub.shape", a),
                (f"sub.logpdf {fixed.tolist()}", marginal.logpdf(fixed)),
                ("conditional.location", mu),
                ("conditional.shape", shape),
                ("conditional.df", df + len(obs) if df else 0),
                ("linear.location", direction @ center + offset),
                ("linear.shape", direction @ scale @ direction.T),
                ("linear.logpdf [1,2]", affine.logpdf([1, 2])),
                ("law.log_densities rows", base.logpdf(check)),
                ("law.densities rows", base.pdf(check)),
                ("law.log_likelihood rows", base.logpdf(check).sum()),
                (
                    "conditional.log_densities unobserved",
                    base.logpdf(fixed_rows) - marginal.logpdf(fixed),
                ),
            ]
            if df != 1.5:
                cov = scale if not df else scale * (df / (df - 2))
                cases += [("law.vector_mean", center), ("law.vector_covariance", cov)]
            suite.run(["::vectors", "::methods"], setup, cases)


def vector_draws(suite):
    mean = np.array([1.0, -2.0, 3.0])
    shape = np.array([[4, 2, 0], [2, 10, 3], [0, 3, 2]])
    lower = np.linalg.cholesky(shape)
    for df in [0, 7]:
        seed = 27

        def uniform():
            nonlocal seed
            seed = 16807 * seed % 2147483647
            return seed / 2147483647

        def normal():
            while True:
                a = 2 * uniform() - 1
                b = 2 * uniform() - 1
                r = a * a + b * b
                if 0 < r < 1:
                    return a * math.sqrt(-2 * math.log(r) / r)

        samples = []
        for _ in range(5):
            z = np.array([normal() for _ in mean])
            if df:
                z *= math.sqrt(df / stats.chi2.ppf(uniform(), df))
            samples.append(mean + lower @ z)
        law = "multivariate_t 7" if df else "multivariate_normal"
        fn = "rmvt 27 5 7" if df else "rmvnorm 27 5"
        density = "dmvt 7" if df else "dmvnorm"
        ref = (
            stats.multivariate_t(mean, shape, df) if df else stats.multivariate_normal(mean, shape)
        )
        setup = f"""
my mu = {mean.tolist()}
my s = {shape.tolist()}
my law = {law} mu s
my first = law.draw 27 2
my second = law.draw first.seed 3
my all = {fn} mu s
"""
        suite.run(
            ["::vectors"],
            setup,
            [
                ("first.values", samples[:2]),
                ("second.values", samples[2:]),
                ("all.values", samples),
                ("second.seed", seed),
                ("all.seed", seed),
                (f"{density} mu s [2,1,4]", ref.pdf([2, 1, 4])),
            ],
        )

    rng = np.random.default_rng(419)
    rows = rng.normal(size=(17, 3))
    location = rows.mean(axis=0)
    covariance = np.cov(rows, rowvar=False, ddof=0)
    law = stats.multivariate_normal(location, covariance)
    suite.run(
        ["::methods"],
        f"my x = {rows.tolist()}\nmy law = x.fit_gaussian",
        [
            ("law.location", location),
            ("law.shape", covariance),
            ("law.log_densities x", law.logpdf(rows)),
            ("law.log_likelihood x", law.logpdf(rows).sum()),
        ],
    )

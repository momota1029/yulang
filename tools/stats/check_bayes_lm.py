"""Conjugate regression against SciPy and direct Gaussian conditioning."""

import numpy as np
from check_bayes import _uniforms
from scipy import stats


def conjugate_regression(suite):
    rng = np.random.default_rng(73)
    for n, k in [(15, 2), (3, 5), (8, 0), (10, 3)]:
        x = rng.normal(size=(n, k))
        if k == 3:
            x[:, 2] = x[:, 0]
        y = rng.normal(size=n)
        test = rng.normal(size=(4, k))
        p = k + 1
        center = rng.normal(size=p)
        a = rng.normal(size=(p, p))
        covariance = a @ a.T + 0.5 * np.eye(p)
        shape, scale = 1.75, 1.25
        prior = f"linear_prior {center.tolist()} {covariance.tolist()} {shape} {scale}"
        m = n // 2
        setup = f"""
my prior = {prior}
my fit = prior.update {x.tolist()} {y.tolist()}
my start = prior.update {x[:m].tolist()} {y[:m].tolist()}
my chunked = start.update {x[m:].tolist()} {y[m:].tolist()}
my test = {test.tolist()}
my table = fit.credible 0.9
my mu = fit.mean_interval 0.9 test
my pred = fit.predict_interval 0.9 test
"""
        # Work in observation space, independently of the standardized QR.
        design = np.column_stack([np.ones(n), x])
        points = np.column_stack([np.ones(len(test)), test])
        latent = design @ covariance
        omega = np.eye(n) + latent @ design.T
        delta = y - design @ center
        gain = np.linalg.solve(omega, latent).T
        b = center + gain @ delta
        v = covariance - gain @ latent
        alpha = shape + n / 2
        rate = scale + delta @ np.linalg.solve(omega, delta) / 2
        evidence = stats.multivariate_t.logpdf(
            y, loc=design @ center, shape=omega * scale / shape, df=2 * shape
        )
        df = 2 * alpha
        critical = stats.t.ppf(0.95, df)
        beta_scale = np.sqrt(v.diagonal() * rate / alpha)
        mean = points @ b
        h = np.diag(points @ v @ points.T)
        mu_scale = np.sqrt(h * rate / alpha)
        pred_scale = np.sqrt((1 + h) * rate / alpha)
        suite.run(
            ["::bayes_lm", "::estimates"],
            setup,
            [
                ("fit.coefficients", b),
                ("fit.shape", alpha),
                ("fit.scale", rate),
                ("fit.vcov", v * rate / (alpha - 1)),
                ("fit.log_evidence", evidence),
                ("chunked.log_evidence", evidence),
                ("chunked.coefficients", b),
                ("chunked.vcov", v * rate / (alpha - 1)),
                ("chunked.scale", rate),
                ("(fitted_pairs chunked).fitted", design @ b),
                ("(estimates chunked).stderr", np.sqrt(v.diagonal() * rate / (alpha - 1))),
                ("(fit.coefficient_law 0).cdf 0", stats.t.cdf(-b[0] / beta_scale[0], df)),
                ("fit.variance_law.ppf 0.2", stats.invgamma.ppf(0.2, alpha, scale=rate)),
                ("table.lower", b - critical * beta_scale),
                ("table.upper", b + critical * beta_scale),
                ("table.scale", beta_scale),
                ("table.df", df),
                ("mu.estimate", mean),
                ("mu.lower", mean - critical * mu_scale),
                ("mu.upper", mean + critical * mu_scale),
                ("pred.estimate", mean),
                ("pred.lower", mean - critical * pred_scale),
                ("pred.upper", mean + critical * pred_scale),
                ("(fit.mean_law test[0]).ppf 0.05", mean[0] - critical * mu_scale[0]),
                ("(fit.predictive test[1]).ppf 0.95", mean[1] + critical * pred_scale[1]),
            ],
        )
    sample_predictive(suite)


def sample_predictive(suite):
    x = np.array([[1, -1], [1, 0], [1, 2], [1, 3]])
    y = np.array([0, 0.75, 1.5, 3])
    test = np.array([[1, -0.5], [1, 1.0], [1, 1.0]])
    precision = x.T @ x + 2 * np.eye(2)
    b = np.linalg.solve(precision, x.T @ y)
    rate = 3 + 0.5 * (y @ y - b @ precision @ b)
    shape = 3 + len(y) / 2
    # In this isotropic case the standardized QR uses this same triangular root.
    r = np.linalg.cholesky(precision).T
    stream = iter(_uniforms(142, 1000)[1])

    def normal():
        while True:
            u, v = 2 * next(stream) - 1, 2 * next(stream) - 1
            s = u * u + v * v
            if 0 < s < 1:
                return u * np.sqrt(-2 * np.log(s) / s)

    def draw():
        variance = stats.invgamma.ppf(next(stream), shape, scale=rate)
        beta = b + np.sqrt(variance) * np.linalg.solve(r, [normal(), normal()])
        z = np.array([normal() for _ in range(len(test))])
        return variance, beta, test @ beta + np.sqrt(variance) * z

    variance, beta, predictions = zip(*(draw() for _ in range(8)), strict=True)
    suite.run(
        ["::methods"],
        f"""
my fit = {x[:, 1:].tolist()}.bayes_lm 2 3 3 {y.tolist()}
my result = fit.posterior_predict 142 8 {test[:, 1:].tolist()}
my first = fit.draw 142 1
""",
        [
            ("result.variance", variance),
            ("result.coefficients", beta),
            ("result.predictions", predictions),
            ("first.variance[0]", variance[0]),
            ("first.coefficients[0]", beta[0]),
        ],
    )

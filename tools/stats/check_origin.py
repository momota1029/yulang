"""Zero-intercept regression, with and without precision weights."""

import numpy as np
from scipy.stats import f, t


def regression_origin(suite):
    rng = np.random.default_rng(6723)
    x = rng.normal(size=(25, 3))
    y = x @ [0.4, 0.8, -1.2] + rng.normal(size=len(x))
    new = np.vstack([np.zeros(3), x[:2], rng.normal(size=(4, 3))])
    for weighted in [False, True]:
        w = np.exp(rng.normal(size=len(y))) if weighted else np.ones(len(y))
        z = x * np.sqrt(w[:, None])
        n, p = z.shape
        df = n - p
        beta, *_ = np.linalg.lstsq(z, y * np.sqrt(w), rcond=None)
        fitted = x @ beta
        rss = w @ ((fitted - y) ** 2)
        sigma = np.sqrt(rss / df)
        cov = np.linalg.inv(z.T @ z) * sigma**2
        ll = (np.log(w).sum() - n * (1 + np.log(2 * np.pi * rss / n))) / 2
        total = w @ (y * y)
        statistic = ((total - rss) / p) / (rss / df)
        terms = [
            ("m.coefficients", beta),
            ("m.fitted", fitted),
            ("m.residuals", y - fitted),
            ("m.sigma", sigma),
            ("m.vcov", cov),
            ("m.stderr", np.sqrt(cov.diagonal())),
            ("origin_loglik m", ll),
            ("aic m", 2 * (p + 1) - 2 * ll),
            ("s.uncentered_r_squared", 1 - rss / total),
            ("s.adjusted_r_squared", 1 - n * sigma**2 / total),
            ("s.statistic", statistic),
            ("s.p_value", f.sf(statistic, p, df)),
            ("m.predict test", new @ beta),
            ("(m.lm_table 0.95).statistic", beta / np.sqrt(cov.diagonal())),
        ]
        for name, extra in [("ci", 0), ("pi", sigma**2)]:
            mu = new @ beta
            error = np.sqrt(np.diag(new @ cov @ new.T) + extra)
            radius = t.ppf(0.975, df) * error
            terms.extend(
                [
                    (f"{name}.estimate", mu),
                    (f"{name}.stderr", error),
                    (f"{name}.lower", mu - radius),
                    (f"{name}.upper", mu + radius),
                ]
            )
        call = "weighted_lm_origin w x y" if weighted else "lm_origin x y"
        suite.run(
            ["::origin", "::fitting"],
            f"""
my x = {x.tolist()}
my y = {y.tolist()}
my w = {w.tolist()}
my test = {new.tolist()}
my m = {call}
my s = origin_summary m
my ci = origin_interval 0.95 m test
my pi = origin_prediction_interval 0.95 m test
""",
            terms,
        )


def r_origin(suite):
    ref = suite.r_values(
        [
            """local({
x=cbind(c(1,3,2,4,5),c(3,0,1,3,6))
w=c(3,1,4,2,2)
y=c(2,1,4,9,21)
m=lm(y~0+x,weights=w)
s=summary(m)
c(coef(m),s$coefficients[,2],s$r.squared,s$adj.r.squared,logLik(m),AIC(m),BIC(m),s$fstatistic[1])
})"""
        ]
    )
    suite.run(
        ["::methods"],
        """
my x = [[1,3],[3,0],[2,1],[4,3],[5,6]]
my m = x.weighted_lm_origin [3,1,4,2,2] [2,1,4,9,21]
""",
        [
            ("m.coefficients", ref[:2]),
            ("m.stderr", ref[2:4]),
            ("m.summary.uncentered_r_squared", ref[4]),
            ("m.summary.adjusted_r_squared", ref[5]),
            ("m.maximized_loglik", ref[6]),
            ("m.aic", ref[7]),
            ("m.bic", ref[8]),
            ("m.summary.statistic", ref[9]),
        ],
    )

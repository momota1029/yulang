"""Compare the group QR algorithm with a dense marginal covariance and nlme."""

import json

import numpy as np
from scipy import optimize, stats


def observations(slope):
    rng = np.random.default_rng(718)
    codes = np.repeat(np.arange(7), [3, 5, 4, 6, 2, 5, 5])
    n = len(codes)
    x = rng.normal(size=(n, 2))
    loading = x[:, 1] if slope else np.ones(n)
    z = np.eye(7)[codes] * loading[:, None]
    y = 1.3 + x @ [0.5, 2.3] + z @ rng.normal(size=7) * 1.8 + rng.normal(size=n) * 0.6
    perm = rng.permutation(n)
    return x[perm], y[perm], loading[perm], z[perm], codes[perm]


def setup(slope, restricted, x, y, z, codes):
    method = "random_slope" if slope else "random_intercept"
    method += "" if restricted else "_ml"
    labels = [str(i) for i in codes]
    return f"""
my x = {x.tolist()}
my y = {y.tolist()}
my z = {z.tolist()}
my g = {json.dumps(labels)}
my m = x.{method} g {"z" if slope else ""} y
"""


def dense(t, a, y, zz, restricted):
    n, p = a.shape
    df = n - p if restricted else n
    v = np.eye(n) + t * zz
    precision = np.linalg.inv(v)
    gram = a.T @ precision @ a
    cov = np.linalg.inv(gram)
    b = cov @ a.T @ precision @ y
    e = y - a @ b
    var = e @ precision @ e / df
    ll = df * (np.log(2 * np.pi * var) + 1) + np.linalg.slogdet(v)[1]
    score = np.trace(precision @ zz) - e @ precision @ zz @ precision @ e / var
    if restricted:
        ll += np.linalg.slogdet(gram)[1]
        score -= np.trace(cov @ a.T @ precision @ zz @ precision @ a)
    return score, -0.5 * ll, var, cov * var, b, precision


def mixed_models(suite, use_r, use_statsmodels):
    for slope in [False, True]:
        x, y, loading, z, groups = observations(slope)
        a = np.column_stack((np.ones(len(y)), x))
        n, p = a.shape
        zz = z @ z.T
        seen = list(dict.fromkeys(groups))
        for restricted in [False, True]:
            df = n - p if restricted else n

            t = optimize.brentq(
                lambda value, *args: dense(value, *args)[0],
                0,
                1e4,
                args=(a, y, zz, restricted),
                xtol=1e-13,
            )
            _, ll, var, cov, b, inv = dense(t, a, y, zz, restricted)
            random = t * z.T @ inv @ (y - a @ b)
            fitted = a @ b + z @ random
            test = np.array([[0.8, 0.3], [-0.5, -1.2], [0.9, 1.5]])
            at = np.column_stack([np.ones(len(test)), test])
            test_z = test[:, 1] if slope else np.ones(len(test))
            # Two seen groups, one new. The last row has no covariance with training.
            cross = z[:, [0, 2, 1]].T * t * test_z[:, None]
            cross[-1] = 0
            adjust = at - cross @ inv @ a
            se = var * (1 + t * test_z**2 - np.diag(cross @ inv @ cross.T))
            se = np.sqrt(se + np.diag(adjust @ cov @ adjust.T))
            population = at @ b
            pred = population + cross @ inv @ (y - a @ b)
            critical = stats.norm.ppf(0.975)
            program = setup(slope, restricted, x, y, loading, groups)
            program += f"""
my test = {test.tolist()}
my ids = ["0","2","new"]
my w = {test_z.tolist()}
my ci = m.random_interval 0.95 ids w test
my means = m.mean_interval 0.95 test
"""
            cases = [
                ("m.coefficients", b),
                ("m.stderr", np.sqrt(np.diag(cov))),
                ("m.sigma", np.sqrt(var)),
                ("m.random_sd", np.sqrt(var * t)),
                ("m.vcov", cov),
                ("m.log_likelihood", ll),
                ("m.random", random[seen]),
                ("m.population", a @ b),
                ("m.fitted", fitted),
                ("m.fitted_pairs.residuals", y - fitted),
                ("m.aic", 2 * (p + 2) - 2 * ll),
                ("m.bic", (p + 2) * np.log(df) - 2 * ll),
                ("m.predict test", population),
                ("m.predict_random ids w test", pred),
                ("means.stderr", np.sqrt(np.diag(at @ cov @ at.T))),
                ("ci.estimate", pred),
                ("ci.stderr", se),
                ("ci.lower", pred - critical * se),
                ("ci.upper", pred + critical * se),
            ]
            if not slope:
                cases += [
                    ("m.predict_groups ids test", pred),
                    ("(m.group_interval 0.95 ids test).stderr", se),
                    ("m.intraclass_correlation", t / (1 + t)),
                ]
            suite.run(["::methods"], program, cases, atol=2e-11)
            if use_r:
                ref = suite.r_values(
                    [
                        f"""local({{
                    library(nlme)
                    d=data.frame(y=c({",".join(map(str, y))}),x=c({",".join(map(str, x[:, 0]))}),
                     u=c({",".join(map(str, x[:, 1]))}),g=factor(c({",".join(map(str, groups))})))
                    m=lme(y~x+u,d,random={"~0+u|g" if slope else "~1|g"},
                     method="{"REML" if restricted else "ML"}",
                     control=lmeControl(msTol=1e-10,tolerance=1e-10,msMaxIter=200))
                    c(fixef(m),sqrt(diag(vcov(m))),m$sigma,ranef(m)[,1],fitted(m),logLik(m),AIC(m),BIC(m))
                    }})"""
                    ]
                )
                suite.run(
                    ["::methods"],
                    program,
                    [
                        ("m.coefficients", ref[:3]),
                        ("m.stderr", ref[3:6]),
                        ("m.sigma", ref[6]),
                        ("m.random", np.array(ref[7:14])[seen]),
                        ("m.fitted", ref[14:-3]),
                        ("m.log_likelihood", ref[-3]),
                        ("m.aic", ref[-2]),
                        ("m.bic", ref[-1]),
                    ],
                    rtol=3e-6,
                    atol=3e-7,
                )
            if use_statsmodels:
                from statsmodels.regression.mixed_linear_model import MixedLM

                ref = MixedLM(y, a, groups=groups, exog_re=loading[:, None]).fit(
                    reml=restricted, method="bfgs", gtol=1e-8
                )
                assert ref.converged
                suite.run(
                    ["::methods"],
                    program,
                    [
                        ("m.coefficients", ref.fe_params),
                        ("m.log_likelihood", ref.llf),
                        ("m.sigma", np.sqrt(ref.scale)),
                        ("m.random_sd", np.sqrt(ref.cov_re[0, 0])),
                        ("m.fitted", ref.fittedvalues),
                    ],
                    rtol=2e-5,
                    atol=2e-6,
                )

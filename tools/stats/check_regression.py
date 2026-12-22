"""Regression diagnostics against direct refits, R, NumPy and statsmodels."""

import json

import numpy as np
from scipy import stats


def diagnostics(suite, use_r, use_statsmodels):
    rng = np.random.default_rng(1234)
    n = 24
    x = rng.normal(size=(n, 3))
    x[:, 2] += 1.5 * x[:, 0]
    a = np.column_stack((np.ones(n), x))
    p = a.shape[1]
    y = a @ [2.0, -1.5, 0.3, 1.0] + rng.normal(size=n) * (1 + x[:, 0] ** 2)
    groups = np.arange(n) % 6
    names = json.dumps([str(g) for g in groups])
    c = np.array([0.5, -0.75, 0.0, 1.5])
    for weighted in (False, True):
        w = rng.uniform(0.1, 2.0, size=n) if weighted else np.ones(n)
        f = "weighted_lm w" if weighted else "lm"
        setup = f"""
my x = {x.tolist()}
my y = {y.tolist()}
my w = {w.tolist()}
my groups = {names}
my fit = {f} x y
my influence_result = influence fit x
my student = studentized fit x
my deleted = leave_one_out fit x
my info = lm_information fit
my contrast = linear_contrast 0.95 0.25 {c.tolist()} fit
"""
        z = np.sqrt(w)[:, None] * a
        target = np.sqrt(w) * y
        b = np.linalg.lstsq(z, target, rcond=None)[0]
        fitted = a @ b
        rss = np.sum((target - z @ b) ** 2)
        sigma = np.sqrt(rss / (n - p))
        gram = np.linalg.inv(z.T @ z)
        q = np.linalg.qr(z, mode="reduced")[0]
        h = np.sum(q**2, axis=1)
        mse = rss / n
        ll = -0.5 * n * (1 + np.log(2 * np.pi * mse)) + 0.5 * np.log(w).sum()
        estimate = c @ b
        se = sigma * np.sqrt(c @ gram @ c)
        p_value = 2 * stats.t.sf(abs((estimate - 0.25) / se), n - p)
        prediction, cook, scales, dffits = [], [], [], []
        for i in range(n):
            train = np.arange(n) != i
            beta = np.linalg.lstsq(z[train], target[train], rcond=None)[0]
            prediction.append(a[i] @ beta)
            scale = np.sqrt(np.sum((target[train] - z[train] @ beta) ** 2) / (n - p - 1))
            scales.append(scale)
            dffits.append(((z @ b)[i] - z[i] @ beta) / (scale * np.sqrt(h[i])))
            cook.append(np.sum((z @ (b - beta)) ** 2) / (p * sigma**2))
        vif = []
        for j in range(1, p):
            others = np.delete(z, j, axis=1)
            residual = z[:, j] - others @ np.linalg.lstsq(others, z[:, j], rcond=None)[0]
            vif.append(
                np.sum(w * (a[:, j] - np.average(a[:, j], weights=w)) ** 2) / np.sum(residual**2)
            )
        cases = [
            ("influence_result.leverage", h),
            ("influence_result.standardized", np.sqrt(w) * (y - fitted) / (sigma * np.sqrt(1 - h))),
            ("influence_result.cooks_distance", cook),
            ("student.sigma", scales),
            ("student.dffits", dffits),
            ("deleted.predictions", prediction),
            ("deleted.residuals", y - prediction),
            ("deleted.press", np.sum(w * (y - prediction) ** 2)),
            ("info.log_likelihood", ll),
            ("info.aic", 2 * (p + 1) - 2 * ll),
            ("info.bic", np.log(n) * (p + 1) - 2 * ll),
            ("contrast.estimate", estimate),
            ("contrast.stderr", se),
            ("contrast.p_value", p_value),
            ("contrast.lower", estimate - stats.t.ppf(0.975, n - p) * se),
            ("vif fit x", vif),
        ]
        if use_statsmodels:
            from statsmodels.regression.linear_model import WLS
            from statsmodels.stats.sandwich_covariance import cov_cluster, cov_hac

            result = WLS(y, a, weights=w).fit()
            for name in ("HC0", "HC1", "HC2", "HC3"):
                cases.append((f'robust_vcov "{name}" fit x', getattr(result, "cov_" + name)))
                cov = getattr(result, "cov_" + name)
                cases.append((f"{name.lower()}_vcov fit x", cov))
                cases.append((f"({name.lower()}_table 0.95 fit x).stderr", np.sqrt(cov.diagonal())))
            clustered = cov_cluster(result, groups)
            cases += [
                ("(cluster_vcov groups fit x).vcov", clustered),
                ("(cluster_table 0.95 groups fit x).stderr", np.sqrt(clustered.diagonal())),
                ('(robust_table 0.95 "HC3" fit x).stderr', result.HC3_se),
                ("hac_vcov 0 fit x", result.cov_HC0),
                ("hac_vcov 3 fit x", cov_hac(result, nlags=3, use_correction=False)),
            ]
        suite.run(["::model", "::diagnostics"], setup, cases, rtol=1e-9, atol=5e-12)
        if use_r:
            code = f"""{{x=matrix(c({",".join(map(str, x.flat))}),ncol=3,byrow=TRUE)
            y=c({",".join(map(str, y))})
            w=c({",".join(map(str, w))})
            m=lm(y~x,weights=w)
            c(hatvalues(m),rstandard(m),rstudent(m),cooks.distance(m),dffits(m),logLik(m),AIC(m),BIC(m))}}"""
            vals = suite.r_values([code])
            suite.run(
                ["::model", "::diagnostics"],
                setup,
                [
                    ("influence_result.leverage", vals[:n]),
                    ("influence_result.standardized", vals[n : 2 * n]),
                    ("student.residuals", vals[2 * n : 3 * n]),
                    ("influence_result.cooks_distance", vals[3 * n : 4 * n]),
                    ("student.dffits", vals[4 * n : 5 * n]),
                    ("info.log_likelihood", vals[-3]),
                    ("info.aic", vals[-2]),
                    ("info.bic", vals[-1]),
                ],
                rtol=1e-9,
                atol=5e-12,
            )


def penalties(suite):
    from sklearn.linear_model import ElasticNet, Lasso, Ridge
    from sklearn.model_selection import PredefinedSplit, cross_val_score

    rng = np.random.default_rng(8746)
    for n, p in ((35, 6), (9, 17)):
        a = rng.normal(size=(n, p))
        a[:, 0] = 7.0
        a[:, 1] *= 4.0
        a[:, 2] *= 0.5
        y = a @ rng.normal(size=p) + rng.normal(scale=0.3, size=n)
        new = rng.normal(size=(5, p))
        new[:, 0] = 7.0
        setup = f"""
my x = {a.tolist()}
my y = {y.tolist()}
my test = {new.tolist()}
my r = ridge 1.25 x y
my e = elastic_net 0.32 0.55 x y
my l = lasso 0.25 x y
my l2 = elastic_net 0.15 0.0 x y
"""
        bound = max(abs((a - a.mean(axis=0)).T @ (y - y.mean()))) / n
        cases = [("lasso_alpha_max x y", bound)]
        for name, model in [
            ("r", Ridge(alpha=1.25)),
            ("e", ElasticNet(alpha=0.32, l1_ratio=0.55, max_iter=20000, tol=1e-13)),
            ("l", Lasso(alpha=0.25, max_iter=20000, tol=1e-13)),
            ("l2", Ridge(alpha=n * 0.15)),
        ]:
            model.fit(a, y)
            cases.extend(
                [
                    (f"{name}.coefficients", np.r_[model.intercept_, model.coef_]),
                    (f"predict {name} test", model.predict(new)),
                    (f"{name}.fitted", model.predict(a)),
                    (f"{name}.residuals", y - model.predict(a)),
                    (f"if {name}.converged: 1 else: 0", 1),
                ]
            )
        suite.run(["::regularized", "::model"], setup, cases, atol=5e-8, rtol=5e-8)
        if n < p:
            continue
        ids = np.arange(n) % 4
        alphas = [1e-3, 0.04, 0.1, 0.25, 0.8, 2.5]
        split = PredefinedSplit(ids)
        setup += f"""
my alphas = {alphas}
my ids = {ids.tolist()}
my rc = ridge_cv alphas ids x y
my lc = lasso_cv alphas ids x y
my ec = elastic_net_cv 0.3 alphas ids x y
"""
        cases = []
        for name, model in [
            ("rc", Ridge()),
            ("lc", Lasso(max_iter=20000, tol=1e-13)),
            ("ec", ElasticNet(l1_ratio=0.3, max_iter=20000, tol=1e-13)),
        ]:
            scores = []
            for alpha in alphas:
                model.set_params(alpha=alpha)
                scores.append(
                    -cross_val_score(model, a, y, scoring="neg_mean_squared_error", cv=split)
                )
            means = np.mean(scores, axis=1)
            best = np.argmin(means)
            model.set_params(alpha=alphas[best]).fit(a, y)
            cases.extend(
                [
                    (f"{name}.fold_mse", scores),
                    (f"{name}.mean_mse", means),
                    (f"{name}.index", best),
                    (f"{name}.alpha", alphas[best]),
                    (f"predict {name}.model test", model.predict(new)),
                ]
            )
        suite.run(["::regularized", "::model"], setup, cases, atol=5e-8, rtol=5e-8)

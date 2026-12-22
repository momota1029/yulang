"""Fits, uncertainty, multivariate transforms, holdout and forecasts."""

import ast
import math
import subprocess
import tempfile
from pathlib import Path

import numpy as np
from scipy import stats


def models(suite, use_r):
    x = np.array([[1.0, 1.0], [2.0, 3.0], [3.0, 0.0], [4.0, 5.0], [5.0, 2.0]])
    design = np.column_stack((np.ones(len(x)), x))
    y = np.array([3.0, 5.0, 2.0, 9.0, 4.0])
    w = np.arange(1.0, 6.0)
    b = np.linalg.lstsq(design, y, rcond=None)[0]
    weighted = np.linalg.lstsq(design * np.sqrt(w[:, None]), y * np.sqrt(w), rcond=None)[0]
    error = y - design @ b
    sigma = np.linalg.norm(error) / np.sqrt(2.0)
    se = sigma * np.sqrt(np.diag(np.linalg.inv(design.T @ design)))
    setup = f"""my x = {x.tolist()}
my y = {y.tolist()}
my fit = lm x y
my wfit = weighted_lm {w.tolist()} x y
my rows = [[-1],[-1],[-1],[-1],[1],[1],[1],[1]]
my labels = [0,1,0,0,1,1,0,1]
my logit = logistic 30 rows labels
my scores = [0.1,0.8,0.8,0.4,0.1]
my truth = [0,1,0,1,0]
"""
    cases = [
        ("fit.coefficients", b),
        ("fit.stderr", se),
        ("fit.sigma", sigma),
        ("fit.residuals", error),
        ("fit.fitted", design @ b),
        ("predict fit [[1,2],[3,4]]", np.array([[1.0, 1.0, 2.0], [1.0, 3.0, 4.0]]) @ b),
        ("wfit.coefficients", weighted),
        ("(linear_fit [1,2,3,4,5] y).slope", stats.linregress(w, y).slope),
        ("rmse y fit.fitted", np.sqrt(np.mean(error**2))),
        ("mae y fit.fitted", np.abs(error).mean()),
        ("mse y fit.fitted", np.mean(error**2)),
        ("median_absolute_error y fit.fitted", np.median(np.abs(error))),
        ("r_squared y fit.fitted", 1 - np.mean(error**2) / y.var()),
        ("mape y fit.fitted", np.abs(error / y).mean()),
        ("logit.coefficients", [0.0, math.log(3)]),
        ("predict_probability logit [[-1],[0],[1]]", [0.25, 0.5, 0.75]),
        ("log_loss labels logit.fitted", -(3 * math.log(0.75) + math.log(0.25)) / 4),
        ("brier_score truth scores", 0.212),
        ("roc_auc truth scores", 0.75),
        ("average_precision truth scores", (1 / 2 + 2 / 3) / 2),
        ("(binary_report 0.5 truth scores).accuracy", 0.6),
        ("(confusion 0.4 truth scores).tp", 2),
        ("(confusion 0.4 truth scores).fp", 1),
    ]
    if use_r:
        r_fit = "lm(c(3,5,2,9,4)~c(1,2,3,4,5)+c(1,3,0,5,2))"
        r_logit = "glm(c(0,1,0,0,1,1,0,1)~rep(c(-1,1),each=4),family=binomial(),control=glm.control(epsilon=1e-12))"
        cases += [
            ("fit.coefficients", suite.r_values([f"coef({r_fit})"])),
            ("fit.stderr", suite.r_values([f"coef(summary({r_fit}))[,2]"])),
            ("logit.coefficients", suite.r_values([f"coef({r_logit})"])),
        ]
    suite.run(["::model", "::metrics"], setup, cases)

    rows = np.array(
        [[1.0, 2.0, 3.0], [2.0, 4.0, 7.0], [3.0, 1.0, 2.0], [5.0, 3.0, 1.0], [0.0, 3.0, 1.0]]
    )
    centered = rows - rows.mean(axis=0)
    _, singular, components = np.linalg.svd(centered, full_matrices=False)
    setup = f"""my rows = {rows.tolist()}
my fit = pca rows
my scores = project_pca fit rows
"""
    cases = [
        ("column_means rows", rows.mean(axis=0)),
        ("transpose rows", rows.T),
        ("covariance_matrix rows", np.cov(rows.T)),
        ("correlation_matrix rows", np.corrcoef(rows.T)),
        ("standardize(standardizer rows,rows)", stats.zscore(rows)),
        ("fit.variance", singular**2 / (len(rows) - 1)),
        ("fit.explained_ratio", singular**2 / (singular**2).sum()),
        ("covariance_matrix scores", np.diag(singular**2 / (len(rows) - 1))),
    ]
    suite.run(["::multivariate"], setup, cases)
    # A simultaneous sign flip of one axis and its scores has no effect.
    program = "use std::stats::multivariate::*\n" + setup + "say fit.components\nsay scores\n"
    result = subprocess.check_output([suite.binary, "run"], input=program, text=True, timeout=30)
    axes, scores = map(ast.literal_eval, result.splitlines())
    np.testing.assert_allclose(np.abs(axes), np.abs(components), atol=2e-12)
    np.testing.assert_allclose(np.array(scores) @ axes, centered, atol=2e-12)
    suite.count += 2


def reports(suite, use_r):
    x = np.array([[1, 1], [2, 3], [3, 0], [4, 5], [5, 2]], dtype=float)
    design = np.column_stack((np.ones(len(x)), x))
    y = np.array([3.0, 5.0, 2.0, 9.0, 4.0])
    new = np.array([[1.0, 0.0, 1.0], [1.0, 3.5, 2.5], [1.0, 6.0, -2.0]])
    setup = f"""my x = {x.tolist()}
my y = {y.tolist()}
my new = {new[:, 1:].tolist()}
my base = lm x y
my weighted = weighted_lm [1,2,3,4,5] x y
my logit = logistic 40 [[-1],[-1],[-1],[-1],[1],[1],[1],[1]] [0,1,0,0,1,1,0,1]
my wald = glm_table 0.95 logit
"""
    se = math.sqrt(2.0 / 3.0)
    z = math.log(3.0) / se
    cases = [
        ("wald.statistic", [0.0, z]),
        ("wald.p_value", [1.0, 2 * stats.norm.sf(z)]),
        ("wald.lower", np.array([0.0, math.log(3.0)]) - stats.norm.ppf(0.975) * se),
    ]
    for ident, w in [("base", np.ones(5)), ("weighted", np.arange(1.0, 6.0))]:
        setup += f"""my {ident}_summary = lm_summary {ident}
my {ident}_table = lm_table 0.95 {ident}
my {ident}_mean = mean_interval 0.95 {ident} new
my {ident}_prediction = prediction_interval 0.95 {ident} new
"""
        d = design * np.sqrt(w[:, None])
        b = np.linalg.lstsq(d, y * np.sqrt(w), rcond=None)[0]
        dof = len(y) - len(b)
        rss = np.sum(w * (y - design @ b) ** 2)
        tss = np.sum(w * (y - np.average(y, weights=w)) ** 2)
        cov = np.linalg.inv(d.T @ d) * rss / dof
        se = np.sqrt(np.diag(cov))
        critical = stats.t.ppf(0.975, dof)
        statistic = ((tss - rss) / (len(b) - 1)) / (rss / dof)
        mean_se = np.sqrt(np.diag(new @ cov @ new.T))
        pred_se = np.sqrt(mean_se**2 + rss / dof)
        cases.extend(
            [
                (f"{ident}_summary.r_squared", 1 - rss / tss),
                (f"{ident}_summary.adjusted_r_squared", 1 - rss * (len(y) - 1) / (tss * dof)),
                (f"{ident}_summary.statistic", statistic),
                (f"{ident}_summary.p_value", stats.f.sf(statistic, len(b) - 1, dof)),
                (f"vcov {ident}", cov),
                (f"{ident}_table.statistic", b / se),
                (f"{ident}_table.p_value", 2 * stats.t.sf(np.abs(b / se), dof)),
                (f"{ident}_table.lower", b - critical * se),
                (f"{ident}_table.upper", b + critical * se),
                (f"{ident}_mean.stderr", mean_se),
                (f"{ident}_mean.lower", new @ b - critical * mean_se),
                (f"{ident}_mean.upper", new @ b + critical * mean_se),
                (f"{ident}_prediction.stderr", pred_se),
                (f"{ident}_prediction.lower", new @ b - critical * pred_se),
                (f"{ident}_prediction.upper", new @ b + critical * pred_se),
            ]
        )
        if use_r:
            data = "data.frame(y=c(3,5,2,9,4),x=1:5+0.0,z=c(1,3,0,5,2))"
            weight = ",weights=1:5" if ident == "weighted" else ""
            model = f"lm(y~x+z,data={data}{weight})"
            future = "data.frame(x=c(0,3.5,6),z=c(1,2.5,-2))"
            cases.extend(
                [
                    (f"{ident}_table.p_value", suite.r_values([f"coef(summary({model}))[,4]"])),
                    (f"{ident}_table.lower", suite.r_values([f"confint({model})[,1]"])),
                    (
                        f"{ident}_mean.lower",
                        suite.r_values([f"predict({model},{future},interval='confidence')[,2]"]),
                    ),
                    (
                        f"{ident}_prediction.upper",
                        suite.r_values(
                            [f"predict({model},{future},interval='prediction',weights=1)[,3]"]
                        ),
                    ),
                ]
            )
    suite.run(["::model", "::report"], setup, cases)


def air_quality(suite):
    # Let R export its own data, including quoted headers and NA fields.
    # The Yulang script must derive the same holdout from the original rows.
    with tempfile.TemporaryDirectory() as tmp:
        table = Path(tmp, "airquality.csv")
        script = """
d <- datasets::airquality
write.csv(d,'airquality.csv',row.names=FALSE)
observed <- na.omit(d)
train <- subset(observed,Month < 9)
test <- subset(observed,Month == 9)
fit <- lm(Ozone~Solar.R+Wind+Temp,train)
pred <- predict(fit,test,interval='prediction')
err <- test$Ozone - pred[,1]
cat(sprintf('%.17g', c(nrow(d),nrow(train),nrow(test),coef(fit),
                        sqrt(mean(err^2)),mean(abs(err)),pred[1,])),sep='\\n')
"""
        values = subprocess.check_output(
            ["Rscript", "--vanilla", "-e", script], cwd=tmp, text=True, timeout=30
        )
        actual = subprocess.check_output(
            [suite.binary, "run", "examples/stats/airquality.yu", "--", table],
            text=True,
            timeout=60,
        )
        reference = np.array([float(v) for v in values.splitlines()])
        assert reference.shape == (12,)
        for line, want in zip(actual.splitlines(), np.split(reference, [3, 7, 9]), strict=True):
            np.testing.assert_allclose(ast.literal_eval(line), want, rtol=2e-10, atol=2e-12)
            suite.count += 1


def time_series(suite, use_r, use_statsmodels):
    x = np.array([1, 2, 4, 8, 3, 9, 8, 4, 2, 2, 1, 4, 2, 4, 6, 2], dtype=float)
    y = np.array([2, 4, 3, 1, 0, 3, 4, 5, 2, 4, 2, 7, 3, 2, 1, 3], dtype=float)
    setup = f"""my x = {x.tolist()}
my y = {y.tolist()}
my ar = ar_fit 3 x
my lb = ljung_box 6 3 ar.residuals
my bp = box_pierce 6 3 ar.residuals
"""
    lags = np.lib.stride_tricks.sliding_window_view(x, 4)[:, -2::-1]
    design = np.column_stack([np.ones(len(lags)), lags])
    b = np.linalg.lstsq(design, x[3:], rcond=None)[0]
    resid = x[3:] - design @ b
    combined = x.tolist()
    for _ in range(4):
        combined.append(b @ np.array([1.0] + combined[-3:][::-1]))
    ccf = np.correlate(stats.zscore(x), stats.zscore(y), "full") / len(x)
    cases = [
        ("lag_matrix 3 x", lags),
        ("ar.coefficients", b),
        ("ar.residuals", resid),
        ("forecast_ar 4 ar", combined[-4:]),
        ("durbin_watson ar.residuals", sum(np.diff(resid) ** 2) / sum(resid**2)),
        ("seasonal_naive 3 7 x", np.resize(x[-3:], 7)),
        ("ccf 4 x y", ccf[len(x) - 5 : len(x) + 4]),
    ]
    if use_r:
        col = f"c({','.join(map(str, x))})"
        other = f"c({','.join(map(str, y))})"
        errors = f"resid(lm(embed({col},4)[,1]~embed({col},4)[,-1]))"
        cases.extend(
            [
                ("pacf 5 x", suite.r_values([f"1,pacf({col},lag.max=5,plot=FALSE)$acf"])),
                ("ccf 4 x y", suite.r_values([f"ccf({col},{other},lag.max=4,plot=FALSE)$acf"])),
                (
                    "lb.p_value",
                    suite.r_values([f"Box.test({errors},lag=6,type='Ljung-Box',fitdf=3)$p.value"])[
                        0
                    ],
                ),
                (
                    "bp.statistic",
                    suite.r_values(
                        [f"Box.test({errors},lag=6,type='Box-Pierce',fitdf=3)$statistic"]
                    )[0],
                ),
            ]
        )
    if use_statsmodels:
        from statsmodels.stats.diagnostic import acorr_ljungbox
        from statsmodels.stats.stattools import durbin_watson
        from statsmodels.tsa.ar_model import AutoReg
        from statsmodels.tsa.stattools import pacf

        fit = AutoReg(x, lags=3).fit()
        serial = acorr_ljungbox(fit.resid, [6], boxpierce=True, model_df=3).iloc[0]
        cases.extend(
            [
                ("ar.coefficients", fit.params),
                ("ar.residuals", fit.resid),
                ("forecast_ar 4 ar", fit.forecast(4)),
                ("durbin_watson ar.residuals", durbin_watson(fit.resid)),
                ("pacf 5 x", pacf(x, nlags=5, method="ldb")),
                ("lb.statistic", serial.lb_stat),
                ("lb.p_value", serial.lb_pvalue),
                ("bp.statistic", serial.bp_stat),
                ("bp.p_value", serial.bp_pvalue),
            ]
        )
    suite.run(["::series", "::forecast"], setup, cases)


def poisson(suite, use_r):
    setup = """my predictors = [[-1],[-1],[0],[0],[1],[1],[2],[2]]
my fit = poisson_fit 40 predictors [0,2,3,1,5,3,7,9]
"""
    cases = [
        ("fit.coefficients", [math.log(2), math.log(2)]),
        ("predict_count fit [[-1],[0],[1],[2]]", [1.0, 2.0, 4.0, 8.0]),
        ("fit.stderr", np.sqrt(np.diag(np.linalg.inv([[30, 38], [38, 74]])))),
    ]
    if use_r:
        model = "glm(c(0,2,3,1,5,3,7,9)~rep(-1:2,each=2),family=poisson())"
        cases.append(("fit.deviance", suite.r_values([f"deviance({model})"])[0]))
    suite.run(["::model"], setup, cases)


def clustering(suite):
    from scipy.cluster.vq import kmeans2

    rows = np.array([[1.0, 2.0], [5.0, 4.0], [3.0, 0.0], [6.0, 5.0], [7.0, 6.0]])
    initial = rows[[0, 2]]
    centers, labels = kmeans2(rows, initial, iter=20, minit="matrix")
    setup = f"my fit = kmeans 20 {initial.tolist()} {rows.tolist()}\n"
    suite.run(
        ["::multivariate"],
        setup,
        [
            ("fit.centers", centers),
            ("fit.labels", labels),
            ("fit.inertia", np.square(rows - centers[labels]).sum()),
            ("cluster_labels fit.centers [[2,2],[5,5]]", [1, 0]),
        ],
    )

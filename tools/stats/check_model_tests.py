"""Residual diagnostics, prediction lags and pre-specified breaks."""

import inspect

import numpy as np
from scipy import stats


def _samples():
    rng = np.random.default_rng(3210)
    x = rng.normal(size=(64, 2))
    y = 5 + x @ [0.6, 2.0] + rng.normal(scale=np.exp(0.35 * x[:, 1]))
    y[32:] += 0.8 - x[32:, 0] * 1.2
    return x, y


def break_tests(suite):
    x, y = _samples()
    a = np.column_stack([np.ones(len(y)), x])
    n, p = a.shape
    cases = []
    setup = [f"my x = {x.tolist()}", f"my y = {y.tolist()}"]
    rss = np.linalg.lstsq(a, y, rcond=None)[1].item()
    for split in [17, 32]:
        start = split + 5
        name = f"chow{split}"
        setup.append(f"my {name} = chow_test {split} x y")
        b1, s1, *_ = np.linalg.lstsq(a[:split], y[:split], rcond=None)
        b2, s2, *_ = np.linalg.lstsq(a[split:], y[split:], rcond=None)
        full = (s1 + s2).item()
        df = n - 2 * p
        f = (rss - full) / p / (full / df)
        cases.extend(
            [
                (f"{name}.statistic", f),
                (f"{name}.p_value", stats.f.sf(f, p, df)),
                (f"{name}.df1", p),
                (f"{name}.df2", df),
                (f"{name}.before", b1),
                (f"{name}.after", b2),
                (f"{name}.difference", b2 - b1),
            ]
        )
        name = f"gq{split}"
        setup.append(f"my {name} = goldfeld_quandt {split} {start} x y")
        _, s2, *_ = np.linalg.lstsq(a[start:], y[start:], rcond=None)
        d1, d2 = n - start - p, split - p
        f = (s2.item() / d1) / (s1.item() / d2)
        lo, hi = stats.f.cdf(f, d1, d2), stats.f.sf(f, d1, d2)
        cases.extend(
            [
                (f"{name}.statistic", f),
                (f"{name}.p_value", 2 * min(lo, hi)),
                (f"{name}.df1", d1),
                (f"{name}.df2", d2),
                (f"{name}.increasing", hi),
                (f"{name}.decreasing", lo),
            ]
        )
    suite.run(["::model_tests"], "\n".join(setup), cases)


def statsmodels_model_tests(suite):
    import statsmodels.api as sm
    from statsmodels.stats import diagnostic
    from statsmodels.tsa.stattools import grangercausalitytests

    x, y = _samples()

    def original(fn):
        return (
            {"result_object": False} if "result_object" in inspect.signature(fn).parameters else {}
        )

    for columns in [x, np.column_stack([x, np.arange(len(x)) % 2])]:
        a = sm.add_constant(columns)
        fit = sm.OLS(y, a).fit()
        e = fit.resid
        cases = []
        setup = [f"my x = {columns.tolist()}", f"my y = {y.tolist()}", "my e = (lm x y).residuals"]
        arch = diagnostic.het_arch
        bg = diagnostic.acorr_breusch_godfrey
        for i, (call, ref) in enumerate(
            [
                ("breusch_pagan x e", diagnostic.het_breuschpagan(e, a)),
                ("breusch_pagan_normal x e", diagnostic.het_breuschpagan(e, a, robust=False)),
                ("white_test x e", diagnostic.het_white(e, a)),
                ("arch_test 4 e", arch(e, nlags=4, **original(arch))),
                ("arch_lm 3 2 e", arch(e, nlags=3, ddof=2, **original(arch))),
                ("breusch_godfrey 2 x y", bg(fit, nlags=2, **original(bg))),
                ("breusch_godfrey 5 x y", bg(fit, nlags=5, **original(bg))),
            ]
        ):
            setup.append(f"my test{i} = {call}")
            cases.extend(
                (f"test{i}.{field}", value)
                for field, value in zip(
                    ["statistic", "p_value", "f_statistic", "f_p_value"], ref, strict=True
                )
            )
        for degree in [2, 3, 4]:
            ref = diagnostic.linear_reset(fit, power=degree, use_f=True)
            setup.append(f"my reset{degree} = reset_test {degree} x y")
            cases.extend(
                [
                    (f"reset{degree}.statistic", float(np.squeeze(ref.statistic))),
                    (f"reset{degree}.p_value", float(np.squeeze(ref.pvalue))),
                ]
            )
        suite.run(["::model_tests", "::model"], "\n".join(setup), cases, rtol=5e-9, atol=4e-10)
    for cause, target in [(x[:, 0], y), (y, x[:, 0])]:
        data = np.column_stack([target, cause])
        ref = grangercausalitytests(data, maxlag=5)
        f, p, df2, df1 = np.array([ref[j][0]["ssr_ftest"] for j in range(1, 6)]).T
        suite.run(
            ["::model_tests"],
            f"""
my x = {cause.tolist()}
my y = {target.tolist()}
my m = granger_lags 5 x y
my g = granger_test 3 x y
""",
            [
                ("m.statistic", f),
                ("m.p_value", p),
                ("m.residual_df", df2),
                ("g.df1", df1[2]),
                ("g.df2", df2[2]),
                ("g.statistic", f[2]),
                ("g.p_value", p[2]),
            ],
        )

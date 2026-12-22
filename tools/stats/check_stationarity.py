"""Unit roots, lag alignment and Bartlett long-run variance."""

import inspect
import warnings

import numpy as np
from scipy.signal import lfilter


def bartlett(x, lag):
    n = len(x)
    lags = np.arange(1, lag + 1)
    covariances = [x[j:] @ x[:-j] for j in lags]
    return (x @ x + 2 * np.dot(1 - lags / (lag + 1), covariances)) / n


def unit_root_checks(suite):
    x = np.random.default_rng(452).normal(size=48).cumsum()
    cases = []
    for lag in [0, 1, 6, 26, len(x) - 1]:
        expected = bartlett(x - x.mean(), lag)
        cases.append((f"long_run_variance {lag} x", expected))
    errors = x - x.mean()
    time = np.arange(len(x))
    trend = errors - (time - time.mean()) * np.polyfit(time, x, 1)[0]
    for name, condition in [("kpss_test", errors), ("kpss_trend", trend)]:
        expected = np.sum(condition.cumsum() ** 2) / len(x) ** 2 / bartlett(condition, 2)
        cases.append((f"({name} 2 x).statistic", expected))
    for ntrend, name in enumerate(("adf_no_constant", "adf_test", "adf_trend", "adf_quadratic")):
        dv = np.diff(x)
        lag = 3
        fixed = [time[lag:-1] ** j for j in range(ntrend)]
        design = np.column_stack([x[lag:-1], dv[2:-1], dv[1:-2], dv[:-3], *fixed])
        beta, sse, *_ = np.linalg.lstsq(design, dv[lag:], rcond=None)
        df = design.shape[0] - design.shape[1]
        se = np.sqrt(sse[0] / df * np.linalg.inv(design.T @ design)[0, 0])
        call = f"({name} {lag} x)"
        cases.extend(
            [
                (call + ".level_coefficient", beta[0]),
                (call + ".stderr", se),
                (call + ".statistic", beta[0] / se),
                (call + ".df", df),
            ]
        )
    suite.run(["::stationarity"], f"my x = {x.tolist()}\n", cases)

    # Compare each lag on a single sample, before allowing the final refit.
    aic, bic = [], []
    d = np.diff(x)
    y = d[6:]
    for lag in range(7):
        rows = np.column_stack(
            [np.ones(len(y)), x[6:-1], *(d[6 - i : -i] for i in range(1, lag + 1))]
        )
        _, ss, *_ = np.linalg.lstsq(rows, y, rcond=None)
        deviance = len(y) * (1 + np.log(2 * np.pi * ss[0] / len(y)))
        aic.append(deviance + 2 * (lag + 2))
        bic.append(deviance + np.log(len(y)) * (lag + 2))
    suite.run(
        ["::stationarity"],
        f"my x = {x.tolist()}\n",
        [("(adf_aic 6 x).criteria", aic), ("(adf_bic 6 x).criteria", bic)],
    )


def statsmodels_unit_roots(suite):
    from statsmodels.tools.sm_exceptions import InterpolationWarning
    from statsmodels.tsa.stattools import adfuller, kpss

    # Statsmodels 0.15 has a transition option for named results.
    adf_options = (
        {"result_object": False}
        if "result_object" in inspect.signature(adfuller).parameters
        else {}
    )
    kpss_options = (
        {"result_object": False} if "result_object" in inspect.signature(kpss).parameters else {}
    )
    rng = np.random.default_rng(650)
    noise = rng.standard_normal(83)
    walk = np.cumsum(noise) + 0.15 * np.arange(len(noise))
    series = [
        walk,
        lfilter([1, 0.7], [1, -0.45, 0.32], noise),
        noise,
        walk + np.arange(len(walk)) ** 2 / 20,
    ]
    for i, x in enumerate(series):
        setup = [f"my x = {x.tolist()}"]
        cases = []
        choices = [
            ("adf_no_constant", "n", None),
            ("adf_test", "c", None),
            ("adf_trend", "ct", None),
            ("adf_quadratic", "ctt", None),
        ]
        if i < 2:
            choices.extend(
                [
                    ("adf_aic", "c", "AIC"),
                    ("adf_bic", "c", "BIC"),
                    ("adf_trend_aic", "ct", "AIC"),
                    ("adf_trend_bic", "ct", "BIC"),
                ]
            )
        for j, (fn, regression, method) in enumerate(choices):
            lag = 6 if method else i
            ref = adfuller(x, maxlag=lag, regression=regression, autolag=method, **adf_options)
            ident = f"fit{j}"
            setup.append(f"my {ident} = {fn} {lag} x")
            cases.extend(
                [
                    (f"{ident}.statistic", ref[0]),
                    (f"{ident}.p_value", ref[1]),
                    (f"{ident}.lag", ref[2]),
                    (f"{ident}.n", ref[3]),
                    (f"{ident}.critical", list(ref[4].values())),
                ]
            )
            if method:
                cases.extend(
                    [
                        (f"{ident}.comparison_n", len(x) - 1 - lag),
                        (f"{ident}.criteria[{ref[2]}]", ref[5]),
                    ]
                )
        suite.run(["::stationarity"], "\n".join(setup) + "\n", cases, rtol=2e-8, atol=5e-10)
        setup = [f"my x = {x.tolist()}"]
        cases = []
        for det, plain, auto in [
            ("c", "kpss_test", "kpss_auto"),
            ("ct", "kpss_trend", "kpss_trend_auto"),
        ]:
            for lag in [0, 4, "auto"]:
                with warnings.catch_warnings():
                    warnings.simplefilter("ignore", InterpolationWarning)
                    s, p, k, critical = kpss(x, regression=det, nlags=lag, **kpss_options)
                ident = f"m{len(cases)}"
                call = auto if lag == "auto" else f"{plain} {lag}"
                setup.append(f"my {ident} = {call} x")
                values = list(critical.values())
                cases.extend(
                    [
                        (f"{ident}.statistic", s),
                        (f"{ident}.p_value", p),
                        (f"{ident}.lag", k),
                        (f"{ident}.critical", values),
                        (f"{ident}.p_lower", 0 if s > values[-1] else p),
                        (f"{ident}.p_upper", 1 if s < values[0] else p),
                    ]
                )
        suite.run(["::stationarity"], "\n".join(setup) + "\n", cases, rtol=2e-9, atol=5e-11)

"""Complete windows, ranks with ties, expanding and normalized decay weights."""

import numpy as np


def windows(suite):
    import pandas as pd

    rng = np.random.default_rng(1773)
    a = pd.Series(rng.integers(-5, 8, size=57), dtype=float)
    x = pd.Series(rng.normal(size=len(a)))
    y = x * 0.3 + pd.Series(rng.normal(size=len(a)))
    setup = f"my a = {a.to_list()}\nmy x = {x.to_list()}\nmy y = {y.to_list()}\n"
    for k in (1, 2, 3, 8, 27, 57, 64):
        w = a.rolling(k)
        checks = [
            (f"rolling_min {k} a", w.min().dropna()),
            (f"rolling_max {k} a", w.max().dropna()),
            (f"rolling_median {k} a", w.median().dropna()),
        ]
        for p in (0, 0.03, 0.25, 0.875, 1):
            checks.append((f"rolling_quantile {k} {p} a", w.quantile(p).dropna()))
        if k >= 2:
            checks.extend(
                [
                    (f"rolling_variance {k} x", x.rolling(k).var().dropna()),
                    (f"rolling_sd {k} a", w.std().dropna()),
                    (f"rolling_covariance {k} x y", x.rolling(k).cov(y).dropna()),
                ]
            )
            if k <= len(x):
                left = np.lib.stride_tricks.sliding_window_view(x, k)
                right = np.lib.stride_tricks.sliding_window_view(y, k)
                left = left - left.mean(axis=1, keepdims=True)
                right = right - right.mean(axis=1, keepdims=True)
                cross = (left * right).sum(axis=1)
                slope = cross / (left**2).sum(axis=1)
                corr = cross / (np.linalg.norm(left, axis=1) * np.linalg.norm(right, axis=1))
                checks.extend(
                    [
                        (f"rolling_correlation {k} x y", corr),
                        (f"rolling_slope {k} x y", slope),
                    ]
                )
        suite.run(["::sliding", "::series"], setup, checks)
    expand = x.expanding()
    checks = [
        ("expanding_mean x", expand.mean()),
        ("expanding_variance x", expand.var().dropna()),
        ("expanding_sd x", expand.std().dropna()),
        ("expanding_covariance x y", expand.cov(y).dropna()),
        ("expanding_correlation x y", expand.corr(y).dropna()),
    ]
    for alpha in (0.05, 0.4, 0.9):
        ew = x.ewm(alpha=alpha, adjust=True)
        checks.extend(
            [
                (f"ewm_mean {alpha} x", ew.mean()),
                (f"ewm_variance {alpha} x", ew.var().dropna()),
                (f"ewm_sd {alpha} x", ew.std().dropna()),
                (f"ewm_covariance {alpha} x y", ew.cov(y).dropna()),
                (f"ewm_correlation {alpha} x y", ew.corr(y).dropna()),
            ]
        )
    suite.run(["::sliding"], setup, checks)


def scales(suite):
    x = np.array([1, 5, 2, 4, 9, 7, 3, 1, 8, 4, 0, 3], dtype=float)
    y = np.array([-3, 1, -2, 3, 4, 7, 6, 3, 1, -8, 7, 1], dtype=float)
    xx = np.lib.stride_tricks.sliding_window_view(x, 5)
    yy = np.lib.stride_tricks.sliding_window_view(y, 5)
    corr = [np.corrcoef(a, b)[0, 1] for a, b in zip(xx, yy, strict=True)]
    cov = [np.cov(a, b)[0, 1] for a, b in zip(xx, yy, strict=True)]
    setup = f"""
my tiny = {(x * 1e-250).tolist()}
my huge = {(y * 1e250).tolist()}
my x = {(x + 1e15).tolist()}
my y = {(y - 1e15).tolist()}
"""
    suite.run(
        ["::sliding", "::series"],
        setup,
        [
            ("rolling_sd 5 tiny", xx.std(axis=1, ddof=1) * 1e-250),
            ("rolling_sd 5 huge", yy.std(axis=1, ddof=1) * 1e250),
            ("rolling_sd 5 x", xx.std(axis=1, ddof=1)),
            ("rolling_correlation 5 tiny huge", corr),
            ("rolling_correlation 5 x y", corr),
            ("rolling_covariance 5 tiny huge", cov),
            ("rolling_covariance 5 x y", cov),
        ],
        atol=0.0,
    )


def smoothing(suite):
    for p in (3, 4, 7, 12):
        n = 4 * p + 1
        i = np.arange(n, dtype=float)
        x = 12 + 0.35 * i + 2 * np.sin(2 * np.pi * i / p) + 0.9 * np.cos(i)
        setup = f"my x = {x.tolist()}\n"
        script = f"x <- ts(c{tuple(x.tolist())},frequency={p})"
        calls = []

        def check(yu, expr, size, *, batch=calls):
            batch.append((yu, expr, size))

        for idx, multiplicative in enumerate((False, True)):
            suffix = "_multiplicative" if multiplicative else ""
            mode = "multiplicative" if multiplicative else "additive"
            name = f"d{idx}"
            setup += f"my {name} = decompose{suffix} {p} x\n"
            script += f";{name} <- decompose(x,type='{mode}')"
            centered = n - 2 * (p // 2)
            check(f"{name}.pattern", f"{name}$figure", p)
            check(f"{name}.seasonal", f"{name}$seasonal", n)
            check(f"{name}.trend", f"na.omit({name}$trend)", centered)
            check(f"{name}.residuals", f"na.omit({name}$random)", centered)
        models = [
            ("ses 0.3", "beta=FALSE,gamma=FALSE", 1, 1),
            ("holt 0.3 0.2", "beta=0.2,gamma=FALSE", 2, 2),
            (f"holt_winters {p} 0.3 0.2 0.4", "beta=0.2,gamma=0.4", p, p + 2),
            (
                f"holt_winters_multiplicative {p} 0.3 0.2 0.4",
                "beta=0.2,gamma=0.4,seasonal='multiplicative'",
                p,
                p + 2,
            ),
        ]
        for j, (call, opts, start, parameters) in enumerate(models):
            name = f"m{j}"
            setup += f"my {name} = {call} x\n"
            script += f";{name} <- HoltWinters(x,alpha=0.3,{opts})"
            check(f"{name}.fitted", f"{name}$fitted[,'xhat']", n - start)
            check(f"{name}.residuals", f"residuals({name})", n - start)
            check(f"{name}.sse", f"{name}$SSE", 1)
            coefs = f"[{name}.level]" if j == 0 else f"[{name}.level,{name}.trend]+{name}.seasonal"
            check(coefs, f"coef({name})", parameters)
            check(f"forecast {p + 3} {name}", f"predict({name},{p + 3})", p + 3)
            if j >= 2:
                train, test = x[: 2 * p + 1], x[2 * p + 1 :]
                setup += f"my b{j} = {call} {train.tolist()}\nmy u{j} = update_smoothing b{j} {test.tolist()}\n"
                check(f"forecast {p + 3} u{j}", f"predict({name},{p + 3})", p + 3)
                check(f"u{j}.fitted", f"tail({name}$fitted[,'xhat'],{len(test)})", len(test))
        code = (
            "local({" + script + ";c(" + ",".join(f"as.numeric({r})" for _, r, _ in calls) + ")})"
        )
        values = suite.r_values([code])
        assert len(values) == sum(size for _, _, size in calls)
        cases = []
        for yu, _, size in calls:
            cases.append((yu, values[0] if yu.endswith(".sse") else values[:size]))
            values = values[size:]
        suite.run(["::smoothing"], setup, cases)

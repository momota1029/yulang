"""Conditional ARIMA against SciPy filters, least squares and R stats."""

import numpy as np
from scipy import optimize, signal, stats


def conditional_arima(suite, use_r):
    rng = np.random.default_rng(103)
    for p, d, q in [(2, 0, 0), (0, 0, 2), (1, 0, 1), (2, 0, 1), (1, 1, 1), (1, 2, 0)]:
        series = signal.lfilter(
            [1, 0.45, 0.15][: q + 1], [1, -0.63, 0.31][: p + 1], rng.normal(size=200)
        )[30:]
        if d == 0:
            series += 2.8
        for _ in range(d):
            series = series.cumsum()
        arima_case(suite, series, p, d, q, use_r)
    e = rng.normal(size=40)
    ar = [0.85, -0.43]
    ma = [0.35, 0.12]
    response = signal.lfilter([1, *ma], [1, -ar[0], -ar[1]], e)
    impulses = signal.lfilter([1, *ma], [1, -ar[0], -ar[1]], np.eye(1, 30)[0])
    np.testing.assert_allclose(np.convolve(e, impulses)[:30], response[:30], atol=3e-14)
    suite.run(
        ["::arima"],
        f"my e = {e.tolist()}\n",
        [
            (f"arma_response {ar} {ma} e", response),
            (f"arma_impulse {ar} {ma} 30", impulses),
            (f"arma_innovations [] {ma} 0 (arma_response [] {ma} e)", e),
        ],
    )
    # Score a common conditional sample even for the intercept-only model.
    y = rng.normal(size=55)
    x = np.column_stack([np.ones(53), y[1:-1], y[:-2]])
    criteria = []
    for k in [2, 3, 4]:
        rss = np.linalg.lstsq(x[:, : k - 1], y[2:], rcond=None)[1][0]
        criteria.append(
            53 * (1 + np.log(2 * np.pi * rss / 53)) + 2 * k + 2 * k * (k + 1) / (52 - k)
        )
    suite.run(
        ["::methods"],
        f"my selected = {y.tolist()}.select_arima 2 0 0\n",
        [
            ("selected.aicc", criteria),
            ("selected.orders", [[0, 0, 0], [1, 0, 0], [2, 0, 0]]),
            ("selected.model.aicc", min(criteria)),
            ("selected.model.sample_count", len(y) - 2),
        ],
    )


def arima_case(suite, series, p, d, q, use_r):
    x = np.diff(series, n=d)

    def residuals(b):
        ar, ma = b[:p], b[p : p + q]
        mu = b[-1] if not d else 0
        delta = signal.lfilter([1.0, *(-ar)], [1.0], x - mu)[p:]
        return signal.lfilter([1.0], [1.0, *ma], delta)

    b = optimize.least_squares(
        residuals, np.zeros(p + q + int(not d)), jac="cs", ftol=None, xtol=1e-13, gtol=1e-12
    ).x
    ar, ma = b[:p], b[p : p + q]
    mu = b[-1] if not d else 0
    errors = residuals(b)
    sigma = np.sqrt(np.mean(errors**2))
    history = list(x - mu)
    innovations = list(errors)
    horizon = 8
    for _ in range(horizon):
        a = sum(c * history[-j - 1] for j, c in enumerate(ar))
        m = sum(c * innovations[-j - 1] for j, c in enumerate(ma))
        history.append(a + m)
        innovations.append(0)
    pred = np.array(history[-horizon:]) + mu
    psi = signal.lfilter([1, *ma], [1, *(-ar)], np.eye(1, horizon)[0])
    for i in range(d, 0, -1):
        pred = pred.cumsum() + np.diff(series, n=i - 1)[-1]
        psi = psi.cumsum()
    se = sigma * np.sqrt(np.cumsum(psi**2))
    setup = f"""
my xs = {series.tolist()}
my m = xs.arima_fit {p} {d} {q}
my ci = m.forecast_interval 0.95 {horizon}
"""
    cases = [
        ("m.ar", ar),
        ("m.ma", ma),
        ("m.location", mu),
        ("m.residuals", errors),
        ("m.sigma", sigma),
        ("m.fitted", series[d + p :] - errors),
        ("m.log_likelihood", stats.norm.logpdf(errors, scale=sigma).sum()),
        (f"m.forecast {horizon}", pred),
        ("ci.stderr", se),
        ("ci.lower", pred - stats.norm.ppf(0.975) * se),
        ("ci.upper", pred + stats.norm.ppf(0.975) * se),
        ("m.forecast_at 2", pred[1]),
    ]
    suite.run(["::methods"], setup, cases, rtol=5e-8, atol=5e-8)
    if use_r:
        ref = suite.r_values(
            [
                f"""local({{
                x=c({",".join(map(str, series))})
                m=arima(x,order=c({p},{d},{q}),method='CSS',
                        optim.control=list(reltol=1e-13,ndeps=rep(1e-6,{len(b)})))
                stopifnot(m$code==0)
                c(m$coef,sqrt(m$sigma2),tail(m$residuals,4))
                }})"""
            ]
        )
        cases = [
            ("m.ar", ref[:p]),
            ("m.ma", ref[p : p + q]),
            ("m.sigma", ref[-5]),
        ]
        if not d:
            cases.append(("m.location", ref[p + q]))
        cases += [(f"m.residuals[{len(errors) - 4 + j}]", v) for j, v in enumerate(ref[-4:])]
        suite.run(["::methods"], setup, cases, rtol=3e-6, atol=2e-6)

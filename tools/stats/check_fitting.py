"""Likelihood estimates, optimized scores and the law returned by each fit."""

import numpy as np
from scipy import optimize, special, stats


def mle_laws(x):
    """With location fixed to zero for positive-support families."""
    z = np.log(x)

    def weibull_score(a):
        weights = np.exp(a * (z - z.max()))
        return np.average(z, weights=weights) - z.mean() - 1 / a

    def logistic_mle(sample):
        def score(par):
            loc, s = par
            u = (sample - loc) / s
            r = np.tanh(0.5 * u)
            return r.sum(), u @ r - len(sample)

        model = optimize.root(score, stats.logistic.fit(sample), tol=1e-12)
        np.testing.assert_allclose(score(model.x), 0, atol=1e-10)
        return model.x

    n, s = stats.norm.fit(x)
    a, _, b = stats.lognorm.fit(x, floc=0)
    yield "normal", [n, s], stats.norm(n, s)
    yield "lognormal", [np.log(b), a], stats.lognorm(a, scale=b)
    _, s = stats.expon.fit(x, floc=0)
    yield "exponential", [1 / s], stats.expon(scale=s)
    m, s = stats.laplace.fit(x)
    yield "laplace", [m, s], stats.laplace(m, s)
    m, s = stats.uniform.fit(x)
    yield "uniform", [m, m + s], stats.uniform(m, s)
    _, s = stats.rayleigh.fit(x, floc=0)
    yield "rayleigh", [s], stats.rayleigh(scale=s)
    a, _, s = stats.pareto.fit(x, floc=0)
    yield "pareto", [a, s], stats.pareto(a, scale=s)
    a, _, s = stats.gamma.fit(x, floc=0)
    yield "gamma", [a, 1 / s], stats.gamma(a, scale=s)
    a, _, s = stats.gamma.fit(1 / x, floc=0)
    yield "inverse_gamma", [a, 1 / s], stats.invgamma(a, scale=1 / s)
    a = optimize.brentq(weibull_score, 1e-7, 1e5, xtol=1e-14)
    s = np.exp((special.logsumexp(a * z) - np.log(x.size)) / a)
    yield "weibull", [a, s], stats.weibull_min(a, scale=s)
    m, s = stats.gumbel_r.fit(x)
    yield "gumbel", [m, s], stats.gumbel_r(m, s)
    m, s = logistic_mle(x)
    yield "logistic", [m, s], stats.logistic(m, s)
    m, s = logistic_mle(z)
    yield "loglogistic", [1 / s, np.exp(m)], stats.fisk(1 / s, scale=np.exp(m))
    if x.max() < 1:
        a, b, _, _ = stats.beta.fit(x, floc=0, fscale=1)
        yield "beta", [a, b], stats.beta(a, b)


def continuous_fits(suite):
    samples = [
        [0.6, 0.9, 1.5, 2.8, 6.5, 5, 4.7],
        [0.125, 0.1, 0.25, 0.5, 0.375, 0.75, 0.875, 0.25],
        [0.001, 0.16, 1.1, 0.75, 1.9, 0.99, 8.0, 400.0, 0.16],
    ]
    for sample in samples:
        x = np.asarray(sample)
        setup = f"my x = {sample}\n"
        point = np.median(x)
        n = len(x)
        cases = []
        for name, params, law in mle_laws(x):
            key = f"m_{name}"
            setup += f"my {key} = x.fit_{name}\n"
            k = len(params)
            ll = law.logpdf(x).sum()
            aic = 2 * (k - ll)
            if not np.isfinite(ll):
                raise ValueError((name, params, x))
            cases.extend(
                [
                    (f"{key}.parameters", params),
                    (f"{key}.log_likelihood", ll),
                    (f"{key}.aic", aic),
                    (f"{key}.bic", k * np.log(n) - 2 * ll),
                    (f"{key}.aicc", aic + 2 * k * (k + 1) / (n - k - 1)),
                    (f"{key}.pdf {point}", law.pdf(point)),
                    (f"{key}.cdf {point}", law.cdf(point)),
                    (f"{key}.sf {point}", law.sf(point)),
                    (f"{key}.ppf 0.87", law.ppf(0.87)),
                ]
            )
        suite.run(["::methods"], setup, cases)

    scores = np.array([5000.0, 5002.0, 5001.0, 5100.0, 8090.0])
    weights = special.softmax(-scores / 2)
    suite.run(["::fitting"], "", [(f"akaike_weights {scores.tolist()}", weights)], atol=0)


def r_fits(suite):
    sample = [0.6, 0.9, 1.5, 2.8, 6.5, 5, 4.7]
    laws = [
        ("normal", "normal"),
        ("exponential", "exponential"),
        ("lognormal", "lognormal"),
        ("gamma", "gamma"),
        ("logistic", "logistic"),
        ("weibull", "weibull"),
    ]
    for name, r_name in laws:
        model = f"MASS::fitdistr(c{tuple(sample)},'{r_name}')"
        refs = suite.r_values(
            [f"{model}$estimate", f"as.numeric(logLik({model}))", f"AIC({model})", f"BIC({model})"]
        )
        suite.run(
            ["::fitting"],
            f"my m = fit_{name} {sample}\n",
            [
                ("m.parameters", refs[:-3]),
                ("m.log_likelihood", refs[-3]),
                ("aic m", refs[-2]),
                ("bic m", refs[-1]),
            ],
            rtol=5e-5 if name in ("gamma", "logistic", "weibull") else 2e-11,
        )


def precise_fits(suite):
    import mpmath as mp

    with mp.workdps(100):
        for sample in (
            [0.25, 0.25000000000000006],
            [0.80000001, 0.8, 0.79999999],
            [0.0001, 0.0002, 0.0003, 0.03, 0.01],
            [0.00001, 0.3, 0.99999],
        ):
            alpha, beta, ll = beta_mle(mp, sample)
            suite.run(
                ["::fitting"],
                f"my m = fit_beta {sample}\n",
                [("m.parameters", [float(alpha), float(beta)]), ("m.log_likelihood", float(ll))],
                rtol=8e-11,
                atol=0,
            )
        for sample in (
            [1.0, 1.0000000000000002],
            [1e200, 1.0000000000000001e200],
            [100.0001, 100.0002, 100.0003],
            [1.2e-120, 1.6e-120, 1.85e-120, 1.8e-120],
        ):
            x = list(map(mp.mpf, sample))
            logs = list(map(mp.log, x))
            avg = mp.fsum(logs) / len(x)
            sd = mp.sqrt(mp.fsum((v - avg) ** 2 for v in logs) / len(x))
            cases = [("m.parameters", [float(avg), float(sd)])]
            setup = f"my x = {sample}\nmy m = fit_lognormal x\n"
            for family, values in (("gamma", x), ("inverse_gamma", [1 / v for v in x])):
                a, b, ll = gamma_mle(mp, values)
                if family == "inverse_gamma":
                    ll -= 2 * mp.fsum(logs)
                setup += f"my fit_{family}_data = fit_{family} x\n"
                cases.extend(
                    [
                        (f"fit_{family}_data.parameters", [float(a), float(b)]),
                        (f"fit_{family}_data.log_likelihood", float(ll)),
                    ]
                )
            suite.run(["::fitting"], setup, cases, rtol=2e-11, atol=0)
        k, s, x, p = map(mp.mpf, [0.001, 1e300, 1e-300, 0.25])
        t = (x / s) ** k
        suite.run(
            ["::dist"],
            "",
            [
                ("pweibull 0.001 1.0e300 1.0e-300", float(1 - mp.exp(-t))),
                ("dweibull 0.001 1.0e300 1.0e-300", float(k * t * mp.exp(-t) / x)),
                ("qweibull 0.001 1.0e300 0.25", float(s * (-mp.log1p(-p)) ** (1 / k))),
            ],
            atol=0,
            rtol=1e-12,
        )


def beta_mle(mp, sample):
    x = list(map(mp.mpf, sample))
    n = len(x)
    m = mp.fsum(x) / n
    v = mp.fsum((a - m) ** 2 for a in x) / n
    f = mp.fsum(mp.log(a) for a in x) / n
    g = mp.fsum(mp.log(1 - a) for a in x) / n
    s = m * (1 - m) / v - 1

    def score(a, b):
        return mp.digamma(a) - mp.digamma(a + b) - f, mp.digamma(b) - mp.digamma(a + b) - g

    a, b = mp.findroot(score, (m * s, (1 - m) * s), tol=mp.mpf("1e-80"), maxsteps=200)
    ll = n * (f * (a - 1) + g * (b - 1) - mp.log(mp.beta(a, b)))
    return a, b, ll


def gamma_mle(mp, x):
    n = len(x)
    m = mp.fsum(x) / n
    logs = mp.fsum(mp.log(v) for v in x)
    gap = mp.log(m) - logs / n

    def score(a):
        return mp.log(a) - mp.digamma(a) - gap

    a = mp.findroot(score, (1 / (2 * gap), 0.6 / gap), tol=mp.mpf("1e-80"), maxsteps=200)
    b = a / m
    return a, b, n * (a * mp.log(b) - mp.loggamma(a) - a) + (a - 1) * logs

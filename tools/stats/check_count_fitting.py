"""Discrete likelihoods, including a negative binomial close to the Poisson limit."""

import json

import numpy as np
from scipy import optimize, special, stats


def size_score(r, x, mu):
    return (special.digamma(r + x) - special.digamma(r)).sum() - x.size * np.log1p(mu / r)


def count_fits(suite):
    for sample in ([0, 8, 4, 1, 6, 1], [0, 1, 2, 0, 1, 2, 0, 5]):
        x = np.array(sample)
        mu = x.mean()
        r = optimize.brentq(size_score, 0.01, 10, args=(x, mu), xtol=1e-14)
        p = r / (r + mu)
        g = 1 / (1 + mu)
        labels = ["blue", "white", "blue", "red", "blue", "white"]
        codes = np.array([0, 1, 0, 2, 0, 1])
        weights = np.bincount(codes) / len(codes)
        flags = [1, 0, 1, 1, 0]
        models = [
            ("poisson", "x.fit_poisson", [mu], stats.poisson(mu), x, 1),
            ("geometric", "x.fit_geometric", [g], stats.geom(g, loc=-1), x, 1),
            ("binomial", "x.fit_binomial 8", [mu / 8], stats.binom(8, mu / 8), x, 1),
            ("nb", "x.fit_negative_binomial", [r, p], stats.nbinom(r, p), x, 2),
            ("bern", "fit_bernoulli 3 5", [0.6], stats.bernoulli(0.6), flags, 1),
            (
                "cat",
                "names.fit_categorical",
                weights,
                stats.rv_discrete(values=(np.arange(3), weights)),
                codes,
                2,
            ),
        ]
        setup = f"my x = {sample}\nmy names = {json.dumps(labels)}\n"
        cases = []
        for key, expr, params, law, values, k in models:
            name = f"m_{key}"
            setup += f"my {name} = {expr}\n"
            ll = law.logpmf(values).sum()
            count = len(values)
            ic = 2 * k - 2 * ll
            cases.extend(
                [
                    (f"{name}.parameters", params),
                    (f"{name}.sample_count", count),
                    (f"{name}.parameter_count", k),
                    (f"{name}.log_likelihood", ll),
                    (f"{name}.aic", ic),
                    (f"{name}.aicc", ic + 2 * k * (k + 1) / (count - k - 1)),
                    (f"{name}.bic", k * np.log(count) - 2 * ll),
                    (f"{name}.pmf 1", law.pmf(1)),
                    (f"{name}.cdf 1", law.cdf(1)),
                    (f"{name}.sf 1", law.sf(1)),
                    (f"{name}.ppf 0.85", law.ppf(0.85)),
                    (f"{name}.between 0 2", law.cdf(2) - law.cdf(0)),
                    (f"{name}.interval(0.90).upper", law.ppf(0.95)),
                ]
            )
        suite.run(["::methods", "::count_fitting"], setup, cases)


def r_count_fits(suite):
    sample = [0, 8, 4, 1, 6, 1]
    for family, reference in (
        ("poisson", "Poisson"),
        ("geometric", "geometric"),
        ("negative_binomial", "negative binomial"),
    ):
        model = f"MASS::fitdistr(c{tuple(sample)},'{reference}')"
        vals = suite.r_values(
            [f"{model}$estimate", f"as.numeric(logLik({model}))", f"AIC({model})", f"BIC({model})"]
        )
        params = vals[:-3]
        if family == "negative_binomial":
            r, mu = params
            params = [r, r / (r + mu)]
        suite.run(
            ["::methods"],
            f"my m = {sample}.fit_{family}\n",
            [
                ("m.parameters", params),
                ("m.log_likelihood", vals[-3]),
                ("m.aic", vals[-2]),
                ("m.bic", vals[-1]),
            ],
            rtol=2e-7 if family == "negative_binomial" else 2e-11,
        )
    exprs = [
        ("dbinom 0 0.3 0", "dbinom(0,0,0.3)"),
        ("dbinom 1000000000000 0.5 500000000000", "dbinom(5e11,1e12,0.5)"),
        ("dnbinom 1e10 0.5 10000000000", "dnbinom(1e10,1e10,0.5)"),
        ("dpois 1e12 1000000000000", "dpois(1e12,1e12)"),
    ]
    refs = suite.r_values([r for _, r in exprs])
    suite.run(["::dist"], "", [(e, ref) for (e, _), ref in zip(exprs, refs, strict=True)], atol=0)


def precise_count_fits(suite):
    import mpmath as mp

    with mp.workdps(100):
        # The variance with denominator n exceeds the mean by just one.
        for width in (100, 10000, 1000000):
            mu = width**2 - 1
            xs = [mu - width, mu + width]
            check_size(suite, mp, xs, (mu**2 // 2, mu**2))
        check_size(suite, mp, [0] * 9 + [2000000000], (0.004, 0.005))

        n = 2**53
        p = 1 - mp.mpf(1) / (4 * n)
        top = p**n
        near = n * (1 - p) * p ** (n - 1)
        suite.run(
            ["::count_fitting"],
            f"my m = fit_binomial {n} {[n, n - 1, n, n]}\n",
            [
                (f"m.pmf {n - 1}", float(near)),
                (f"m.pmf {n}", float(top)),
                (f"m.cdf {n - 1}", float(1 - top)),
                ("m.log_likelihood", float(mp.log(near) + 3 * mp.log(top))),
            ],
            atol=0,
        )


def check_size(suite, mp, xs, bracket):
    mu = mp.fsum(xs) / len(xs)

    def score(r):
        terms = mp.fsum(mp.digamma(r + k) - mp.digamma(r) for k in xs)
        return r**2 * (terms - len(xs) * mp.log1p(mu / r))

    r = mp.findroot(score, bracket, tol=mp.mpf("1e-40"), maxsteps=120)
    p = r / (r + mu)

    def log_mass(k):
        scale = mp.loggamma(r + k) - mp.loggamma(r) - mp.loggamma(k + 1)
        return scale + r * mp.log(p) + k * mp.log1p(-p)

    suite.run(
        ["::count_fitting"],
        f"my m = fit_negative_binomial {xs}\n",
        [
            ("m.parameters", [float(r), float(p)]),
            ("m.log_likelihood", float(mp.fsum(log_mass(k) for k in xs))),
            (f"m.pmf {xs[-1]}", float(mp.exp(log_mass(xs[-1])))),
        ],
        rtol=2e-11,
        atol=0,
    )

"""Check concentrated laws by integrating the original PDF with mpmath."""

import math

from scipy import stats


def concentrated_quantiles(suite):
    ps = [1e-100, 1e-12, 0.02, 0.3, 0.5, 0.78, 0.97, 0.999999999]
    for a, b in [(1e6, 1e6), (1e6, 3e7), (2.2e12, 7.4e11)]:
        # Independent gamma and inverse-gamma references near the switch.
        cases = [(f"qgamma {a} 1 {p}", stats.gamma.ppf(p, a)) for p in ps[3:]]
        cases += [(f"qinvgamma {a} 1 {p}", 1 / stats.gamma.isf(p, a)) for p in ps[:4]]
        suite.run(["::dist"], "", cases, atol=0)
        # The same two-sided probabilities in reflected beta laws sum to one.
        pairs = [(f"qbeta {a} {b} {p} + qbeta {b} {a} {1 - p}", 1) for p in [0.125, 0.5, 0.9375]]
        suite.run(["::dist"], "", pairs, atol=0, rtol=1e-14)


def integrated(suite):
    import mpmath as mp

    with mp.workdps(65):
        for a, b in [(1e6, 1e6), (1e6, 4e6), (1e7, 2e6), (1920000002021205.5, 480000000505301.375)]:
            alpha, beta = mp.mpf(a), mp.mpf(b)
            mu = alpha / (alpha + beta)
            sigma = mp.sqrt(mu * (1 - mu) / (alpha + beta + 1))
            norm = mp.loggamma(alpha) + mp.loggamma(beta) - mp.loggamma(alpha + beta)

            def log_pdf(t, u=alpha, v=beta, c=norm):
                return (u - 1) * mp.log(t) + (v - 1) * mp.log1p(-t) - c

            compare(suite, mp, f"beta {a} {b}", mu, sigma, log_pdf)
        for a, rate in [(1e6, 1), (1e6, 9.125), (1.5e12, 7.3e10)]:
            alpha, r = mp.mpf(a), mp.mpf(rate)
            norm = mp.loggamma(alpha) - alpha * mp.log(r)

            def log_pdf(t, u=alpha, v=r, c=norm):
                return (u - 1) * mp.log(t) - v * t - c

            compare(suite, mp, f"gamma {a} {rate}", alpha / r, mp.sqrt(alpha) / r, log_pdf)


def compare(suite, mp, law, mu, sigma, log_pdf):
    cases = []
    for z in [-35, -12, -3.5, -0.04, 0, 0.5, 3.1, 10, 28]:
        point = float(mu + z * sigma)
        x = mp.mpf(point)
        scale = sigma / (1 + abs((x - mu) / sigma))
        sign = 1 if x > mu else -1
        base = log_pdf(x)

        def integrand(u, t=x, d=sign, h=scale, offset=base):
            return mp.exp(log_pdf(t + d * u * h) - offset)

        density = mp.exp(base)
        mass = mp.quad(integrand, [0, 1, 3, 8, 20, 50, 90]) * scale * density
        lower = 1 - mass if sign > 0 else mass
        upper = mass if sign > 0 else 1 - mass
        cases += [
            (f"d{law} {point}", float(density)),
            (f"p{law} {point}", float(lower)),
            (f"s{law} {point}", float(upper)),
        ]
        if 0 < float(lower) < 0.99:
            cases.append((f"q{law} {float(lower)}", point))
    if not all(math.isfinite(v) for _, v in cases):
        raise ArithmeticError(law)
    suite.run(["::dist"], "", cases, atol=0, rtol=3e-11)

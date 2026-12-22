"""Conjugate updates, marginals, predictive probabilities and seeded draws."""

import numpy as np
from scipy import stats


def conjugate(suite, with_r=False):
    data = [3, -1, 5, 8, -2, 7, 6]
    x = np.asarray(data)
    precision = 1 / 16 + len(x) / 4
    m = (1 / 16 + x.sum() / 4) / precision
    strength = 2.5 + len(x)
    center = (2.5 + x.sum()) / strength
    shape = 1.75 + len(x) / 2
    # Direct evaluation at the posterior center, independent of the
    # within / between decomposition used for the update.
    scale = 3 + 0.5 * (2.5 * (1 - center) ** 2 + np.sum((x - center) ** 2))
    setup = f"""
my x = {data}
my b = beta_prior 0.5 1.5
my g = gamma_prior 2.7 0.4
my n = normal_prior 1 4 2
my ig = normal_inverse_gamma 1 2.5 1.75 3
my b1 = (b.update 2 3).update 3 5
my g1 = (g.update 4 2.5).update 2 4.5
my n1 = (n.update {data[:3]}).update {data[3:]}
my ig1 = (ig.update {data[:3]}).update {data[3:]}
my b2 = b.update 5 8
my g2 = g.update 6 7
my n2 = n.update x
my ig2 = ig.update x
"""
    cases = []
    for i in [1, 2]:
        cases.extend(
            [
                (f"b{i}.mean", 5.5 / 10),
                (f"g{i}.mean", 8.7 / 7.4),
                (f"n{i}.mean", m),
                (f"n{i}.summary.sd", precision**-0.5),
                (f"ig{i}.summary.center", center),
                (f"ig{i}.summary.strength", strength),
                (f"ig{i}.summary.scale", scale),
                (f"ig{i}.summary.shape", shape),
                (f"(b{i}.predictive 11).pmf 6", stats.betabinom.pmf(6, 11, 5.5, 4.5)),
                (f"(g{i}.predictive 4).sf 10", stats.nbinom.sf(10, 8.7, 7.4 / 11.4)),
            ]
        )
    suite.run(["::bayes", "::methods"], setup, cases)
    laws = {
        "b1": (stats.beta(5.5, 4.5), 0.7),
        "g1": (stats.gamma(8.7, scale=1 / 7.4), 1.2),
        "n1": (stats.norm(m, precision**-0.5), 4),
        "n1.predictive": (stats.norm(m, np.sqrt(4 + 1 / precision)), 2),
        "ig1.mean_law": (stats.t(2 * shape, center, np.sqrt(scale / (strength * shape))), 3),
        "ig1.variance_law": (stats.invgamma(shape, scale=scale), 12),
        "ig1.predictive": (
            stats.t(2 * shape, center, np.sqrt((1 + 1 / strength) * scale / shape)),
            7,
        ),
    }
    cases = []
    for name, (law, value) in laws.items():
        cases.extend(
            [
                (f"{name}.pdf {value}", law.pdf(value)),
                (f"{name}.cdf {value}", law.cdf(value)),
                (f"{name}.sf {value}", law.sf(value)),
                (f"{name}.ppf 0.04", law.ppf(0.04)),
                (f"({name}.interval 0.9).upper", law.ppf(0.95)),
            ]
        )
    suite.run(["::bayes"], setup, cases)
    if with_r:
        pairs = [
            ("(b2.interval 0.95).lower", "qbeta(0.025,5.5,4.5)"),
            ("(g2.interval 0.95).upper", "qgamma(0.975,8.7,rate=7.4)"),
            ("(g2.predictive 4).pmf 5", "dnbinom(5,8.7,7.4/11.4)"),
            (
                "ig2.predictive.ppf 0.97",
                f"{center}+qt(0.97,{2 * shape})*sqrt({scale}/{shape}*(1+1/{strength}))",
            ),
            ("dmultinom [0.15,0.6,0.25] [3,4,1]", "dmultinom(c(3,4,1),prob=c(0.15,0.6,0.25))"),
        ]
        expected = suite.r_values([v for _, v in pairs])
        suite.run(["::bayes"], setup, list(zip([k for k, _ in pairs], expected, strict=True)))


def _uniforms(seed, shape):
    values = np.empty(shape)
    for i in range(values.size):
        seed = (16807 * seed) % 2147483647
        values.flat[i] = seed / 2147483647
    return seed, values


def vectors(suite):
    alpha = [0.2, 1.6, 0.5, 5.0]
    ps = [0.1, 0.4, 0.3, 0.2]
    counts = [1, 0, 7, 4]
    n = sum(counts)
    a = np.add(alpha, counts)
    setup = f"""
my alpha = {alpha}
my p = {ps}
my c = {counts}
my prior = dirichlet_prior alpha
my d = (prior.update [1,0,3,2]).update [0,0,4,2]
my direct = prior.update c
"""
    cases = [
        ("prior.logpdf p", stats.dirichlet.logpdf(ps, alpha)),
        ("ddirichlet alpha p", stats.dirichlet.pdf(ps, alpha)),
        ("d.mean", a / a.sum()),
        ("direct.summary.alpha", a),
        ("d.summary.total", a.sum()),
        ("multinomial_logpmf p c", stats.multinomial.logpmf(counts, n, ps)),
        ("dmultinom p c", stats.multinomial.pmf(counts, n, ps)),
        (
            "dirichlet_multinomial_logpmf alpha c",
            stats.dirichlet_multinomial.logpmf(counts, alpha, n),
        ),
        ("ddirichlet_multinomial alpha c", stats.dirichlet_multinomial.pmf(counts, alpha, n)),
        ("dmultinom [0.2,0,0.8] [2,0,3]", stats.binom.pmf(2, 5, 0.2)),
        ("dmultinom [0,1] [1,0]", 0),
    ]
    for i, x in enumerate(a):
        other = a.sum() - x
        cases.extend(
            [
                (f"d.predictive.pmf {i}", x / a.sum()),
                (f"(d.marginal {i}).cdf 0.4", stats.beta.cdf(0.4, x, other)),
                (f"(d.predictive_counts 9 {i}).pmf 3", stats.betabinom.pmf(3, 9, x, other)),
            ]
        )
    suite.run(["::bayes"], setup, cases)

    for params in [alpha, [0.001, 0.5, 2.0], [1.0, 1.0]]:
        a = np.asarray(params)
        k = len(params)
        seed, u = _uniforms(1729, (6, k, 2))
        weights = stats.gamma.ppf(u[:, :, 0], a + (a < 1))
        w = weights * np.where(a < 1, u[:, :, 1] ** (1 / a), 1.0)
        probabilities = w / w.sum(axis=1, keepdims=True)
        last, v = _uniforms(17, (9, k - 1))
        draws = np.zeros((9, k), dtype=int)
        for i, row in enumerate(v):
            left = 19
            for j, z in enumerate(row):
                draws[i, j] = stats.binom.ppf(z, left, a[j] / sum(a[j:]))
                left -= draws[i, j]
            draws[i, -1] = left
        suite.run(
            ["::bayes"],
            f"""
my p = (dirichlet_prior {params}).draw 1729 6
my c = rmultinom 17 9 19 {params}
""",
            [("p.seed", seed), ("p.values", probabilities), ("c.seed", last), ("c.values", draws)],
        )

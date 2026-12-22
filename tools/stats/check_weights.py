"""Relative and repetition weights, including poorly conditioned moments."""

import math
import random
from fractions import Fraction

import numpy as np


def weighted_samples(suite):
    rng = np.random.default_rng(940)
    for n, p in [(4, 2), (7, 4), (15, 6), (34, 3)]:
        x = rng.normal(size=(n, p))
        x[:, 1] += 1.5 * x[:, 0]
        w = rng.lognormal(size=n)
        counts = rng.integers(1, 6, size=n)
        w[0] = counts[1] = 0
        x[0] += 12
        a = np.cov(x.T, aweights=w)
        pop = np.cov(x.T, aweights=w, ddof=0)
        freq = np.cov(x.T, fweights=counts)
        expanded = np.repeat(x, counts, axis=0)
        sd = np.sqrt(np.diag(a))
        corr = a / np.outer(sd, sd)
        suite.run(
            ["::methods"],
            f"""
my x = {x[:, 0].tolist()}
my y = {x[:, 1].tolist()}
my rows = {x.tolist()}
my w = {w.tolist()}
my counts = {counts.tolist()}
""",
            [
                ("x.weighted_mean w", np.average(x[:, 0], weights=w)),
                ("x.weighted_variance w", a[0, 0]),
                ("x.weighted_pvariance w", pop[0, 0]),
                ("x.weighted_sd w", sd[0]),
                ("x.weighted_psd w", np.sqrt(pop[0, 0])),
                ("x.weighted_covariance w y", a[0, 1]),
                ("x.weighted_pcovariance w y", pop[0, 1]),
                ("x.weighted_pearson w y", corr[0, 1]),
                ("rows.weighted_covariance_matrix w", a),
                ("rows.weighted_empirical_covariance w", pop),
                ("rows.weighted_correlation_matrix w", corr),
                ("x.frequency_variance counts", np.var(expanded[:, 0], ddof=1)),
                ("x.frequency_sd counts", np.std(expanded[:, 0], ddof=1)),
                ("x.frequency_covariance counts y", np.cov(expanded.T)[0, 1]),
                ("rows.frequency_covariance_matrix counts", freq),
            ],
        )


def r_weights(suite):
    values = suite.r_values(
        [
            "{x <- as.matrix(mtcars[c('wt','mpg','hp')]); w <- mtcars$cyl; t(x)}",
            "w",
            "{m <- cov.wt(x, wt=w, cor=TRUE); m$cov}",
            "m$cor",
            "cov.wt(x, wt=w, method='ML')$cov",
            "cov(x[rep(seq_len(nrow(x)),w),])",
        ]
    )
    x = np.array(values[:96]).reshape(-1, 3)
    w = np.array(values[96:128])
    a, cor, ml, freq = np.array(values[128:]).reshape(4, 3, 3)
    suite.run(
        ["::covariance"],
        f"my data = {x.tolist()}\nmy w = {w.tolist()}\nmy counts = {w.astype(int).tolist()}",
        [
            ("weighted_covariance_matrix w data", a),
            ("weighted_correlation_matrix w data", cor),
            ("weighted_empirical_covariance w data", ml),
            ("frequency_covariance_matrix counts data", freq),
        ],
    )


def exact_weights(suite):
    """Use pair differences and rational arithmetic, including subnormal outputs."""
    rng = random.Random(4411)
    cases = []

    def column(n):
        return [10.0 ** rng.randint(-300, 300) * rng.choice([-1, 1]) for _ in range(n)]

    for _ in range(500):
        n = rng.randrange(2, 8)
        xs, ys, ws = column(n), column(n), list(map(abs, column(n)))
        x, y, w = [list(map(Fraction, z)) for z in (xs, ys, ws)]
        total = sum(w)
        pairs = [(i, j) for i in range(n) for j in range(i)]
        adjust = 2 * sum(w[i] * w[j] for i, j in pairs)
        var = sum(w[i] * w[j] * (x[i] - x[j]) ** 2 for i, j in pairs)
        cov = sum(w[i] * w[j] * (x[i] - x[j]) * (y[i] - y[j]) for i, j in pairs)
        for expr, reference in [
            (f"weighted_mean {ws} {xs}", sum(w[i] * x[i] for i in range(n)) / total),
            (f"weighted_pvariance {ws} {xs}", var / total**2),
            (f"weighted_variance {ws} {xs}", var / adjust),
            (f"weighted_pcovariance {ws} {xs} {ys}", cov / total**2),
            (f"weighted_covariance {ws} {xs} {ys}", cov / adjust),
        ]:
            try:
                target = float(reference)
            except OverflowError:
                # This grid compares representable results, not infinite outputs.
                continue
            cases.append((expr, target))
    for i in range(0, len(cases), 20):
        suite.run(["", "::weights"], "", cases[i : i + 20], rtol=2e-9, atol=4 * math.ulp(0.0))

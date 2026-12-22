"""Pointwise trajectories, posterior summaries and multi-chain diagnostics."""

import math

import numpy as np
from scipy import signal, stats


def reference_chain(seed, warmup, draws, hamiltonian):
    def uniform():
        nonlocal seed
        seed = (16807 * seed) % 2147483647
        return seed / 2147483647

    def normal():
        while True:
            u, v = 2 * uniform() - 1, 2 * uniform() - 1
            radius = u * u + v * v
            if 0 < radius < 1:
                return u * math.sqrt(-2 * math.log(radius) / radius)

    # A correlated Gaussian. Solve analytically in the reference, use the
    # covariance factorization for the Yulang VectorLaw version.
    precision = np.linalg.inv([[1, 0.5], [0.5, 0.5]])
    x = np.array([1.0, 0.0])
    samples, accepted = [], []
    for i in range(warmup + draws):
        v = np.array([normal(), normal()])
        if hamiltonian:
            y = x.copy()
            p = v.copy()
            for _ in range(5):
                p -= 0.25 * precision @ y
                y += 0.5 * p
                p -= 0.25 * precision @ y
            correction = (v @ v - p @ p) / 2
        else:
            y = x + np.array([1.6, 1.2]) * v
            correction = 0.0
        log_ratio = (x @ precision @ x - y @ precision @ y) / 2 + correction
        accepted.append(math.log(uniform()) < log_ratio)
        if accepted[-1]:
            x = y
        if i >= warmup:
            samples.append(x)
    return np.array(samples), sum(accepted[:warmup]), sum(accepted[warmup:]), seed


def posterior_chains(suite):
    for kind in ("metropolis", "hmc"):
        paths, warm, kept, seed = reference_chain(23, 13, 83, kind == "hmc")
        args = "0.5 5" if kind == "hmc" else "[1.6,1.2]"
        grad = "gradient" if kind == "hmc" else ""
        setup = f"""
my target(x: list float) = -x[0]*x[0]+2*x[0]*x[1]-2*x[1]*x[1]
my gradient(x: list float) = [-2*x[0]+2*x[1],2*x[0]-4*x[1]]
my prior = multivariate_normal [0,0] [[1,0.5],[0.5,0.5]]
my chain = {kind} 23 13 83 {args} target {grad} [1,0]
my law = {kind}_law 23 13 83 {args} prior {grad} [1,0]
my post = chain.posterior 0.9
my interval = shortest_interval 0.8 (chain.trace 0)
"""
        x, y = paths.T
        points = np.sort(x)
        k = math.ceil(0.8 * len(x))
        first = np.argmin(points[k - 1 :] - points[: 1 + len(x) - k])
        suite.run(
            ["::mcmc", "::vectors"],
            setup,
            [
                ("chain.samples", paths),
                ("chain.log_values", -(x**2) + 2 * x * y - 2 * y**2),
                ("chain.final_state", paths[-1]),
                ("chain.trace 0", x),
                ("chain_trace 1 chain", y),
                ("law.samples", paths),
                ("chain.seed", seed),
                ("chain.warmup_accepted", warm),
                ("chain.accepted", kept),
                ("chain.acceptance", kept / len(paths)),
                ("chain.divergences", 0),
                ("post.mean", paths.mean(axis=0)),
                ("post.sd", paths.std(axis=0, ddof=1)),
                ("post.median", np.median(paths, axis=0)),
                ("post.lower", np.quantile(paths, 0.05, axis=0)),
                ("post.upper", np.quantile(paths, 0.95, axis=0)),
                ("interval.lower", points[first]),
                ("interval.upper", points[first + k - 1]),
                ("interval.count", k),
            ],
        )
    # Half-chain and folded ranks are computed independently of ArviZ.
    for v in diagnostic_cases():
        h = v.shape[1] // 2
        splits = np.concatenate((v[:, :h], v[:, -h:]))

        def ratio(x, h=h):
            between = x.mean(axis=1).var(ddof=1)
            within = x.var(axis=1, ddof=1).mean()
            return math.sqrt((h - 1) / h + between / within)

        def score(x):
            ranks = stats.rankdata(x).reshape(x.shape)
            return ratio(stats.norm.ppf((ranks - 0.375) / (x.size + 0.25)))

        suite.run(
            ["::mcmc"],
            f"my x = {v.tolist()}\n",
            [
                ("split_rhat x", ratio(splits)),
                ("rhat x", max(score(splits), score(abs(splits - np.median(splits))))),
            ],
        )


def diagnostic_cases():
    rng = np.random.default_rng(99)
    yield rng.normal(size=(4, 37))
    yield np.round(signal.lfilter([1], [1, -0.82], rng.normal(size=(4, 66))), 1)
    yield rng.normal(size=(3, 41)) * np.array([1, 7, 1])[:, None]
    yield rng.standard_t(3, size=(3, 60)) + np.array([0, 0.2, 4])[:, None]
    yield signal.lfilter([1], [1, 0.78], rng.normal(size=(2, 49)))


def arviz_diagnostics(suite):
    from arviz_stats.base import array_stats as az

    for x in diagnostic_cases():
        size = az.ess(x, method="mean")
        suite.run(
            ["::mcmc"],
            f"my x = {x.tolist()}\nmy d = chain_diagnostics x\n",
            [
                ("d.mean", x.mean()),
                ("d.sd", x.std(ddof=1)),
                ("d.rhat", az.rhat(x)),
                ("d.bulk_ess", az.ess(x, method="bulk")),
                ("d.mean_ess", size),
                ("d.tail_ess", az.ess(x, method="tail", prob=0.05)),
                ("quantile_ess 0.2 x", az.ess(x, method="quantile", prob=0.2)),
                ("d.mcse", x.std(ddof=1) / math.sqrt(size)),
            ],
        )

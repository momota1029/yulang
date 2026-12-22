"""Reconstruct the parametric null distribution with SciPy quantiles."""

import numpy as np
from scipy import stats


def normal_estimate(x):
    return stats.norm(x.mean(), x.std(ddof=1))


def exponential_estimate(x):
    return stats.expon(scale=x.mean())


def reference(estimate, name, seed, b, x):
    """Refit every sample in the same order as the explicit Yulang stream."""

    def distance(sample):
        law = estimate(sample)
        if name == "ks_statistic":
            return stats.kstest(sample, law.cdf).statistic
        if name == "cvm_statistic":
            return stats.cramervonmises(sample, law.cdf).statistic
        times = np.sort(sample)
        n = times.size
        return -n - (2 * np.arange(n) + 1) @ (law.logcdf(times) + law.logsf(times[::-1])) / n

    parent = estimate(x)
    d = distance(x)
    values = []
    for _ in range(b):
        uniforms = []
        for _ in range(len(x)):
            seed = 16807 * seed % 2147483647
            uniforms.append(seed / 2147483647)
        data = parent.ppf(uniforms)
        values.append(distance(data))
    extreme = np.count_nonzero(np.array(values) >= d - 100 * np.finfo(float).eps * d)
    return {
        "statistic": d,
        "p_value": (1 + extreme) / (1 + b),
        "n": len(x),
        "extreme": extreme,
        "seed": seed,
        "values": values,
    }


def refitting(suite):
    x = np.asarray([0.6, 0.9, 1.5, 2.8, 6.5, 5, 4.7])
    choices = [
        (normal_estimate, "ks_statistic", "x.lilliefors 19 49", 49),
        (
            lambda y: stats.norm(*stats.norm.fit(y)),
            "ks_statistic",
            "x.parametric_gof 19 19 fit_normal ks_statistic",
            19,
        ),
        (
            lambda y: stats.laplace(*stats.laplace.fit(y)),
            "cvm_statistic",
            "x.parametric_gof 19 19 fit_laplace cvm_statistic",
            19,
        ),
    ]
    for name in ("ks_statistic", "cvm_statistic", "anderson_statistic"):
        choices.append(
            (exponential_estimate, name, f"x.parametric_gof 19 19 fit_exponential {name}", 19)
        )
    cases = []
    setup = f"my x = {x.tolist()}\n"
    for i, (fit, name, expr, reps) in enumerate(choices):
        setup += f"my gof_{i} = {expr}\n"
        fields = reference(fit, name, 19, reps, x)
        cases.extend((f"gof_{i}.{key}", want) for key, want in fields.items())
    suite.run(["::methods", "::fitting", "::gof"], setup, cases)

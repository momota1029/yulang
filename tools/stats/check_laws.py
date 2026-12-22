"""Additional SciPy families, computed tails and finite-mass sampling."""

import math
from fractions import Fraction

import numpy as np
from scipy import stats


def additional_laws(suite):
    families = [
        ("laplace", "laplace", [2.0, 3.5], -1.0, stats.laplace(2, 3.5)),
        ("gumbel", "gumbel", [-1.0, 1.5], 2.5, stats.gumbel_r(-1, 1.5)),
        ("rayleigh", "rayleigh", [2.75], 0.7, stats.rayleigh(scale=2.75)),
        ("pareto", "pareto", [1.5, 2.0], 5.1, stats.pareto(1.5, scale=2)),
        ("llogis", "loglogistic", [2.5, 2.0], 0.75, stats.fisk(2.5, scale=2)),
        ("triang", "triangular", [-3.0, 1.0, 7.0], 0.25, stats.triang(0.4, loc=-3, scale=10)),
        ("invgamma", "inverse_gamma", [3.5, 1.2], 0.23, stats.invgamma(3.5, scale=1.2)),
        ("betabinom", "beta_binomial", [16, 0.8, 2.0], 4, stats.betabinom(16, 0.8, 2)),
        (
            "cat",
            "categorical",
            [[1, 0, 2, 5, 2]],
            2,
            stats.rv_discrete(values=(np.arange(5), [0.1, 0, 0.2, 0.5, 0.2])),
        ),
    ]
    for suffix, constructor, args, x, law in families:
        params = ",".join(map(str, args))
        op = "pdf" if hasattr(law, "pdf") else "pmf"
        setup = f"my d = {constructor}({params})\nmy limits = d.interval 0.9"
        cases = []
        for prefix, method, point in (
            ("d", op, x),
            ("p", "cdf", x),
            ("s", "sf", x),
            ("q", "ppf", 0.017),
            ("q", "ppf", 0.93),
        ):
            want = getattr(law, method)(point)
            cases += [(f"{prefix}{suffix}({params},{point})", want), (f"d.{method}({point})", want)]
        cases += [
            ("limits.lower", law.ppf(0.05)),
            ("limits.upper", law.ppf(0.95)),
            (f"d.between({x - 1},{x})", law.cdf(x) - law.cdf(x - 1)),
        ]
        suite.run(["::dist", "::laws"], setup, cases, atol=1e-15)
    truncated = stats.truncnorm(8, 9)
    setup = """
my t = (student_t 5).location_scale 2 4
my tail = (normal 0 1).truncated 8 9
my coin = bernoulli 0.3
my c = categorical [1e-25,1.0,0,3e-25]
my split = (categorical [1,0,1]).draw 41 30
"""
    t = stats.t(5, loc=2, scale=4)
    samples = []
    state = 41
    for _ in range(30):
        state = 16807 * state % 2147483647
        samples.append(int(state / 2147483647 > 0.5) * 2)
    cases = [
        ("t.cdf 1", t.cdf(1)),
        ("t.ppf 0.9", t.ppf(0.9)),
        ("t.pdf 0", t.pdf(0)),
        ("tail.cdf 8.1", truncated.cdf(8.1)),
        ("tail.pdf 8.3", truncated.pdf(8.3)),
        ("tail.sf 8.8", truncated.sf(8.8)),
        ("tail.ppf 0.5", truncated.ppf(0.5)),
        ("coin.pmf 0", 0.7),
        ("coin.cdf 0", 0.7),
        ("coin.ppf 0.9", 1),
        ("c.cdf 0", 1e-25),
        ("c.sf 1", 3e-25),
        ("qcat [1,0,1] 0.5", 0),
        ("qcat [1,0,1] 0.5000000000000001", 2),
        ("split.values", samples),
    ]
    suite.run(["::dist", "::laws"], setup, cases, atol=0)


def additional_grid(suite):
    for shape in (0.5, 1.0, 3.25, 19.0):
        families = [
            ("laplace", [-2, shape], stats.laplace(-2, shape)),
            ("rayleigh", [shape], stats.rayleigh(scale=shape)),
            ("pareto", [shape, 0.4], stats.pareto(shape, scale=0.4)),
            ("llogis", [shape, 0.4], stats.fisk(shape, scale=0.4)),
            ("invgamma", [shape, 3], stats.invgamma(shape, scale=3)),
            ("gumbel", [0.7, shape], stats.gumbel_r(0.7, shape)),
        ]
        for name, args, law in families:
            checks = []
            params = ",".join(map(str, args))
            for x in (-0.3, 0, 0.4, 0.7, 1.5, 7.25, 24.0):
                for op, reference in (("d", law.pdf), ("p", law.cdf), ("s", law.sf)):
                    with np.errstate(over="ignore", divide="ignore", invalid="ignore"):
                        value = reference(x)
                    if np.isfinite(value):
                        checks.append((f"{op}{name}({params},{x})", value))
            for p in (1e-7, 0.1, 0.5, 0.67, 0.99, 0.99999):
                checks.append((f"q{name}({params},{p})", law.ppf(p)))
            suite.run(["::dist"], "", checks, atol=3e-14)
    for c in (0, 0.05, 0.7, 1):
        law = stats.triang(c)
        checks = []
        for x in (0, 0.01, 0.05, 0.6, 0.7, 0.99, 1):
            checks.extend(
                [
                    (f"dtriang 0 {c} 1 {x}", law.pdf(x)),
                    (f"ptriang 0 {c} 1 {x}", law.cdf(x)),
                    (f"striang 0 {c} 1 {x}", law.sf(x)),
                ]
            )
        for p in (0.01, 0.05, 0.6, 0.7, 0.99):
            checks.append((f"qtriang 0 {c} 1 {p}", law.ppf(p)))
        suite.run(["::dist"], "", checks)
    for n, a, b in [(0, 1, 1), (1, 0.1, 0.3), (9, 0.25, 0.75), (27, 1, 1), (44, 3, 8), (90, 22, 6)]:
        law = stats.betabinom(n, a, b)
        checks = []
        for k in (-1, 0, n // 2, n - 1, n, n + 1):
            checks.extend(
                [
                    (f"d.pmf({k})", law.pmf(k)),
                    (f"d.cdf({k})", law.cdf(k)),
                    (f"d.sf({k})", law.sf(k)),
                ]
            )
        for p in (0.005, 0.02, 0.17, 0.47, 0.73, 0.995):
            checks.append((f"d.ppf {p}", law.ppf(p)))
        suite.run(["::laws"], f"my d = beta_binomial {n} {a} {b}", checks)
    suite.run(
        ["::dist"],
        "",
        [
            ("qtriang 0 0 1 1e-30", 0.5e-30),
            ("dllogis 2 1 1e-200", 2e-200),
            ("dlaplace 0 1e-300 8e-298", math.exp(-800 - math.log(2e-300))),
            ("dgumbel 0 1e-300 8e-298", math.exp(-800 - math.log(1e-300))),
            ("drayleigh 1e-300 4e-299", math.exp(math.log(40) - 800 - math.log(1e-300))),
            ("sgumbel 0 1 100", np.exp(-100)),
            ("slaplace 0 1 100", 0.5 * np.exp(-100)),
            ("sllogis 4 1 1e20", 1e-80),
            ("spareto 7 1 1e30", 1e-210),
            ("sinvgamma 1 1 1e70", 1e-70),
            ("prayleigh 1 1e-95", 0.5e-190),
        ],
        atol=0,
    )

    # Compute a count-sized rising factorial ratio as an exact rational.
    # A direct difference of log-beta terms loses many digits here.
    cases = []
    for n, a, b in ((1, 10**15, 10**15), (10, 10**12, 2 * 10**12), (20, 10**16, 5 * 10**15)):
        for k in range(n + 1):
            ratio = Fraction(
                math.comb(n, k) * math.prod(range(a, a + k)) * math.prod(range(b, b + n - k)),
                math.prod(range(a + b, a + b + n)),
            )
            cases.append((f"dbetabinom {n} {a}.0 {b}.0 {k}", float(ratio)))
    suite.run(["::dist"], "", cases, atol=0)

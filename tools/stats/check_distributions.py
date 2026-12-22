"""Distribution families, boundaries and optional parameter grids."""

import math

from scipy import stats


def distributions(suite, use_r):
    cases, r_exprs = [], []
    for name, args, x, law in FAMILIES:
        params = ",".join(map(str, args))
        density = law.pdf if hasattr(law, "pdf") else law.pmf
        for op, arg, f in [
            ("d", x, density),
            ("p", x, law.cdf),
            ("s", x, law.sf),
            ("q", 0.025, law.ppf),
            ("q", 0.95, law.ppf),
        ]:
            cases.append((f"{op}{name}({params},{arg})", f(arg)))
            r_exprs.append(
                f"p{name}({arg},{params},lower.tail=FALSE)"
                if op == "s"
                else f"{op}{name}({arg},{params})"
            )
    suite.run(["::dist"], "", cases, atol=0.0)
    if use_r:
        values = suite.r_values(r_exprs)
        suite.run(
            ["::dist"],
            "",
            [(expr, val) for (expr, _), val in zip(cases, values, strict=True)],
            atol=0.0,
        )
    suite.run(
        ["::dist"],
        "",
        [
            ("snorm 0 1 9", stats.norm.sf(9)),
            ("pnorm(0,1,-25)", stats.norm.cdf(-25)),
            ("qnorm 0 1 1.0e-12", stats.norm.ppf(1e-12)),
            ("qt 3 1.0e-6", stats.t.ppf(1e-6, 3)),
            ("st 18 100", stats.t.sf(100, 18)),
            ("schisq 6 130", stats.chi2.sf(130, 6)),
            ("pgamma 5 0.2 0.000001", stats.gamma.cdf(1e-6, 5, scale=5)),
            ("sbeta 2 9 0.9999", stats.beta.sf(0.9999, 2, 9)),
            ("sf 7 12 1200", stats.f.sf(1200, 7, 12)),
            ("sbinom 100 0.03 40", stats.binom.sf(40, 100, 0.03)),
            ("spois 5 60", stats.poisson.sf(60, 5)),
            ("pexp 1 1.0e-15", -math.expm1(-1e-15)),
            ("qgeom 0.5 0.75", 1),
            ("qbinom 5 0.5 0.5", 2),
            ("qpois 0 0.5", 0),
            # The CDF of an odd number of fair trials is exactly one
            # half at floor(n/2), even at the inverse's jump.
            ("qbinom 1001 0.5 0.5", 500),
            ("qbinom 100001 0.5 0.5", 50000),
            ("shyper 80 80 80 79", 1 / math.comb(160, 80)),
            ("phyper 80 80 80 80", 1.0),
            ("shyper 80 80 80 80", 0.0),
        ],
        atol=0.0,
    )


def boundaries(suite):
    # Values far from the unit scale, and exact ties at jumps.
    suite.run(
        ["", "::dist"],
        "",
        [
            ("mean [1.0e308,1.0e308]", 1e308),
            ("sum [1.0e308,1.0e308,-1.0e308,-1.0e308,1.0]", 1.0),
            ("psd [-1.0e308,1.0e308]", 1e308),
            ("weighted_pvariance [1,1] [1.0e16,1.0000000000000002e16]", 1.0),
            ("weighted_pvariance [0,1,1] [1.0e200,1,3]", 1.0),
            ("weighted_pvariance [1,1,0] [1,3,1.0e200]", 1.0),
            ("st 1 1.0e160", 1e-160 / math.pi),
            ("qt 1 1.0e-160", -1e160 / math.pi),
            ("pgamma 100000 1 99999.6666668642", stats.gamma.cdf(99999.6666668642, 100000)),
            ("qhyper 20 20 3 0.5", 1),
            ("qhyper 20 20 15 0.9999999999999999", 15),
        ],
        atol=0.0,
    )


def distribution_grid(suite):
    # Include both tails and both sides of incomplete-function algorithm
    # switches. Only compare finite reference values above the subnormal range.
    laws = []
    for a in [0.02, 0.1, 0.5, 1.0, 3.0, 23.0, 100.0, 500.0, 1000.0, 1e4, 1e5]:
        laws.extend(
            [
                ("t", [a], stats.t(a)),
                ("gamma", [a, 1.0], stats.gamma(a)),
                ("beta", [a, a], stats.beta(a, a)),
                ("f", [7.0, a], stats.f(7, a)),
            ]
        )
    for a, b in [(0.01, 100.0), (0.1, 30.0), (1.0, 1000.0), (4.0, 1e4), (1e4, 0.1)]:
        laws.extend([("beta", [a, b], stats.beta(a, b)), ("beta", [b, a], stats.beta(b, a))])
    for name, args, law in laws:
        params = ",".join(map(str, args))
        cases = []
        for q in [1e-10, 1e-5, 0.01, 0.25, 0.5, 0.75, 0.99, 1 - 1e-5, 1 - 1e-10]:
            x = float(law.ppf(q))
            if x == 0 or not math.isfinite(x) or (name == "beta" and x == 1):
                continue
            for op, f in [("d", law.pdf), ("p", law.cdf), ("s", law.sf)]:
                value = f(x)
                if math.isfinite(value) and value > 1e-280:
                    cases.append((f"{op}{name}({params},{x})", value))
        suite.run(["::dist"], "", cases, atol=0.0)


def discrete_grid(suite):
    # Mass endpoints, support boundaries, and quantiles away from jumps.
    laws = [
        ("binom", [21, 0.0], stats.binom(21, 0.0)),
        ("binom", [21, 1.0], stats.binom(21, 1.0)),
        ("binom", [121, 0.08], stats.binom(121, 0.08)),
        ("binom", [801, 0.8], stats.binom(801, 0.8)),
        ("pois", [0.0], stats.poisson(0.0)),
        ("pois", [550.0], stats.poisson(550.0)),
        ("nbinom", [0.2, 0.8], stats.nbinom(0.2, 0.8)),
        ("nbinom", [25, 0.1], stats.nbinom(25, 0.1)),
        # At p=1 there are always zero failures. Use the equivalent
        # NB(1,1) law: SciPy 1.18.1 geom.ppf at p=1, loc=-1 gives -1.
        ("geom", [1.0], stats.nbinom(1, 1.0)),
        ("geom", [0.04], stats.geom(0.04, loc=-1)),
        ("hyper", [20, 6, 13], stats.hypergeom(26, 20, 13)),
        ("hyper", [80, 80, 80], stats.hypergeom(160, 80, 80)),
        ("hyper", [15, 13, 28], stats.hypergeom(28, 15, 28)),
    ]
    for name, args, law in laws:
        params = ",".join(map(str, args))
        cases = []
        points = {-1, 0, 1, int(law.ppf(0.5))}
        if name in ("binom", "hyper"):
            lo, hi = map(int, law.support())
            points.update([lo - 1, lo, hi, hi + 1])
        for u in [1e-9, 0.025, 0.333, 0.64, 0.999, 1 - 1e-9]:
            k = int(law.ppf(u))
            points.update([k - 1, k, k + 1])
            cases.append((f"q{name}({params},{u})", k))
        for k in sorted(points):
            for op, f in [("d", law.pmf), ("p", law.cdf), ("s", law.sf)]:
                value = f(k)
                if value == 0 or value > 1e-280:
                    cases.append((f"{op}{name}({params},{k})", value))
        suite.run(["::dist"], "", cases, atol=0)


# Yulang and R use the same parameter order after moving x/p to the end.
# SciPy's gamma uses scale, its geometric counts the successful trial.
FAMILIES = [
    ("norm", [1.2, 2.5], -1.1, stats.norm(1.2, 2.5)),
    ("t", [6.25], -2.3, stats.t(6.25)),
    ("chisq", [4.5], 3.2, stats.chi2(4.5)),
    ("gamma", [2.7, 3.5], 0.7, stats.gamma(2.7, scale=1 / 3.5)),
    ("beta", [0.7, 4.9], 0.42, stats.beta(0.7, 4.9)),
    ("f", [3.0, 15.0], 2.0, stats.f(3.0, 15.0)),
    ("unif", [-3.0, 6.0], 2.0, stats.uniform(-3.0, 9.0)),
    ("exp", [1.5], 0.2, stats.expon(scale=1 / 1.5)),
    ("lnorm", [0.3, 0.7], 1.4, stats.lognorm(0.7, scale=math.exp(0.3))),
    ("logis", [-0.8, 1.5], 0.5, stats.logistic(-0.8, 1.5)),
    ("cauchy", [1.0, 0.5], -1.5, stats.cauchy(1.0, 0.5)),
    ("weibull", [0.8, 2.5], 1.4, stats.weibull_min(0.8, scale=2.5)),
    ("binom", [23, 0.4], 8, stats.binom(23, 0.4)),
    ("pois", [8.5], 3, stats.poisson(8.5)),
    ("geom", [0.2], 5, stats.geom(0.2, loc=-1)),
    ("nbinom", [2.5, 0.4], 2, stats.nbinom(2.5, 0.4)),
    ("hyper", [7, 14, 9], 2, stats.hypergeom(21, 7, 9)),
]


def frozen_laws(suite):
    constructors = {
        "norm": "normal",
        "t": "student_t",
        "chisq": "chi_squared",
        "gamma": "gamma_dist",
        "beta": "beta_dist",
        "f": "f_dist",
        "unif": "uniform",
        "exp": "exponential_dist",
        "lnorm": "lognormal",
        "logis": "logistic_dist",
        "cauchy": "cauchy",
        "weibull": "weibull",
        "binom": "binomial",
        "pois": "poisson",
        "geom": "geometric",
        "nbinom": "negative_binomial",
        "hyper": "hypergeometric",
    }
    setup = []
    cases = []
    for name, args, x, law in FAMILIES:
        d = "law_" + name
        setup.append(f"my {d} = {constructors[name]}({','.join(map(str, args))})")
        op = "pdf" if hasattr(law, "pdf") else "pmf"
        for method in (op, "cdf", "sf"):
            cases.append((f"{d}.{method}({x})", getattr(law, method)(x)))
        for p in (0.025, 0.975):
            cases.append((f"{d}.ppf {p}", law.ppf(p)))
        cases.append((f"{d}.between({x - 1},{x})", law.cdf(x) - law.cdf(x - 1)))
    suite.run(["::laws"], "\n".join(setup), cases, atol=1e-15)
    suite.run(
        ["::laws"],
        "",
        [
            ("(normal 0 1).between 8.0 8.2", stats.norm.sf(8) - stats.norm.sf(8.2)),
            (
                "(poisson 3).between 40 44",
                stats.poisson.sf(40, 3) - stats.poisson.sf(44, 3),
            ),
        ],
        atol=0,
    )


def normal_grid(suite):
    """Probe both sides of every piece boundary, including adjacent floats."""
    import numpy as np
    from scipy.special import ndtri

    rng = np.random.default_rng(199)
    ps = np.r_[
        rng.random(512),
        np.exp(rng.uniform(-744, -0.693, 512)),
        np.geomspace(1e-320, 1e-10, 200),
        [5e-324, 1e-323, 0.5, np.nextafter(1.0, 0.0)],
    ]
    split = np.exp(-1 / 0.375**2)
    for p in [0.25, 0.5, 0.75, np.exp(-64.0), split, 1 - split]:
        k = np.float64(p).view(np.int64)
        ps = np.r_[ps, (k + np.arange(-18, 19, dtype=np.int64)).view(np.float64)]
    ps = np.unique(ps)
    for start in range(0, len(ps), 240):
        # Include the previous endpoint so the order is tested across chunks.
        batch = ps[max(start - 1, 0) : start + 240]
        setup = f"""
my ps = {batch.tolist()}
my scores = ps.map (qnorm 0 1)
my reversals(xs: list float) =
    my $count = 0
    for j in 1..<builtin::length xs:
        if xs[j] < xs[j-1]: &count = $count+1
    $count
"""
        suite.run(
            ["::dist"],
            setup,
            [("scores", ndtri(batch)), ("reversals scores", 0)],
            atol=0,
            rtol=3e-15,
        )


def special_functions(suite):
    import numpy as np
    from scipy import special

    xs = np.array(
        [
            1e-100,
            1e-12,
            0.03,
            0.1,
            0.5,
            1.0,
            1.4616321449683623,
            2.0,
            3.8,
            11.999,
            12.0,
            12.001,
            100.0,
            1e3,
            1e6,
            1e15,
            1e30,
            1e130,
        ]
    )
    x = str(xs.tolist())
    suite.run(
        ["::special"],
        f"my x = {x}",
        [
            ("x.map log_gamma", special.gammaln(xs)),
            ("x.map digamma", special.digamma(xs)),
            ("x.map trigamma", special.polygamma(1, xs)),
            ("x.map (log_beta 0.5)", special.betaln(0.5, xs)),
            ("x.map (log_beta 21)", special.betaln(21, xs)),
        ],
    )
    suite.run(
        ["::special"],
        "",
        [
            ("log_beta 5.0e-324 2", -math.log(5e-324) - math.log1p(5e-324)),
            ("log_beta 1.0e308 1.0e308", -(2 * math.log(2.0)) * 1.0e308),
            ("trigamma 1.0e130", 1.0e-130),
            ("trigamma 1.0e-100", 1.0e200),
            ("digamma 1.0e-300", -1.0e300),
        ],
        atol=0,
    )

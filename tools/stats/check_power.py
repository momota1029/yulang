"""Power and Poisson mixtures, using independent central t and F thresholds."""

import math

from scipy import integrate, stats


def noncentral(suite):
    for suffix, constructor, args, x, dist in [
        ("nchisq", "noncentral_chi_squared", "3,4", 5, stats.ncx2(3, 4)),
        ("ncf", "noncentral_f", "2,12,5", 3, stats.ncf(2, 12, 5)),
    ]:
        cases = []
        for prefix, method, point in (
            ("d", "pdf", x),
            ("p", "cdf", x),
            ("s", "sf", x),
            ("q", "ppf", 0.025),
            ("q", "ppf", 0.95),
        ):
            expected = getattr(dist, method)(point)
            cases += [
                (f"{prefix}{suffix}({args},{point})", expected),
                (f"d.{method} {point}", expected),
            ]
        cases += [("d.between 1 3", dist.cdf(3) - dist.cdf(1)), ("d.cdf (-1)", 0), ("d.sf 0", 1)]
        suite.run(["::noncentral"], f"my d = {constructor}({args})", cases, atol=0)


def noncentral_grid(suite):
    # Relative errors matter even in the far tail. Do not let absolute
    # tolerance make a survival function rounded to zero pass.
    families = [
        ("noncentral_chi_squared 2.5 0", stats.chi2(2.5), [0.1, 3, 40]),
        ("noncentral_chi_squared 0.5 0.1", stats.ncx2(0.5, 0.1), [1e-16, 0.1, 3, 80]),
        ("noncentral_chi_squared 1 4", stats.ncx2(1, 4), [0.1, 4, 144, 400]),
        ("noncentral_chi_squared 10 80", stats.ncx2(10, 80), [0.2, 80, 110, 275]),
        ("noncentral_chi_squared 100 1200", stats.ncx2(100, 1200), [650, 1050, 1300, 2000]),
        ("noncentral_f 2.5 5 0", stats.f(2.5, 5), [0.1, 1, 10]),
        ("noncentral_f 0.5 2.5 0.3", stats.ncf(0.5, 2.5, 0.3), [1e-12, 1, 1e8]),
        ("noncentral_f 4 150 10", stats.ncf(4, 150, 10), [1e-6, 1, 5, 30, 200]),
        ("noncentral_f 12 1 65", stats.ncf(12, 1, 65), [0.1, 2, 8]),
        ("noncentral_f 2 37 250", stats.ncf(2, 37, 250), [1, 50, 120, 350]),
        ("noncentral_f 1 12000 8", stats.ncf(1, 12000, 8), [0.001, 4, 10, 50]),
    ]
    for name, law, points in families:
        cases = [
            (f"d.{method} {x}", getattr(law, method)(x))
            for x in points
            for method in ("pdf", "cdf", "sf")
        ]
        suite.run(["::noncentral"], f"my d = {name}", cases, atol=0)
    # F = U/(12 V) here. Condition on U, and integrate the density
    # of U/(12 V) with V ~ chi-square(1). At x=1e12 rounding 1-z
    # before recovering z loses several digits in the usual beta form.
    x = 1e12

    def integrand(u):
        v = u / (12 * x)
        return stats.ncx2.pdf(u, 12, 65) * stats.chi2.pdf(v, 1) * v / x

    density, err = integrate.quad(integrand, 0, math.inf, epsabs=0, epsrel=1e-12)
    assert err < density * 1e-10
    far = stats.ncf(12, 1, 65)
    suite.run(
        ["::noncentral"],
        "my d = noncentral_f 12 1 65",
        [("d.pdf 1e12", density), ("d.cdf 1e12", far.cdf(x)), ("d.sf 1e12", far.sf(x))],
        atol=0,
    )

    for name, law, _ in (families[1], families[3], families[6], families[7]):
        cases = [(f"d.ppf {p}", law.ppf(p)) for p in (1e-5, 0.5, 0.9999)]
        suite.run(["::noncentral"], f"my d = {name}", cases, atol=0)


def planning(suite, use_r, use_statsmodels):
    def t_test(alpha, n1, n2, d):
        df = n1 + n2 - 2 if n2 else n1 - 1
        n = n1 * n2 / (n1 + n2) if n2 else n1
        crit = stats.t.isf(alpha / 2, df)
        nc = d * math.sqrt(n)
        if abs(nc) > 6:
            # Some nct implementations return NaN in the opposite tail.
            # Integrate over the independent chi-square denominator.
            def conditional(v):
                z = crit * math.sqrt(v / df)
                return stats.chi2.pdf(v, df) * (stats.norm.sf(z - nc) + stats.norm.cdf(-z - nc))

            return integrate.quad(conditional, 0, math.inf, epsabs=1e-13, epsrel=1e-13)[0]
        law = stats.nct(df, nc)
        return law.sf(crit) + law.cdf(-crit)

    def normal(alpha, n, d):
        z = stats.norm.isf(alpha / 2)
        shift = math.sqrt(n) * d
        return stats.norm.sf(z - shift) + stats.norm.cdf(-z - shift)

    def prop(n):
        mu = 0.1 * math.sqrt(n)
        z = stats.norm.isf(0.025) * math.sqrt(2 * 0.35 * 0.65)
        s = math.sqrt(0.21 + 0.24)
        return stats.norm.sf((z - mu) / s) + stats.norm.cdf((-z - mu) / s)

    def chi(n):
        return stats.ncx2.sf(stats.chi2.isf(0.05, 3), 3, n * 0.09)

    def anova(n):
        v = 4 * (n - 1)
        return stats.ncf.sf(stats.f.isf(0.05, 3, v), 3, v, n)

    tests = [
        ("t_design 0.05 0.5 1", 2, lambda n: t_test(0.05, n, 0, 0.5)),
        ("two_sample_t_design 0.05 (-1) 2", 2, lambda n: t_test(0.05, n, n, -0.5)),
        ("anova_design 0.05 4 (500.0/3.0) 500", 2, anova),
        ("[120,130,140,150].design_for_means 0.05 500", 2, anova),
        ("normal_design 0.05 1 2", 1, lambda n: normal(0.05, n, 0.5)),
        ("proportion_design 0.05 0.3 0.4", 1, prop),
        ("chisq_design 0.05 3 0.3", 1, chi),
    ]
    for name, start, power in tests:
        target = 0.8
        # Direct enumeration, independent of the bracketed search in Yulang.
        n = next(i for i in range(start, 5000) if power(i) >= target)
        suite.run(
            ["::power", "::methods"],
            f"my plan = {name}\nmy size = plan.sample_size {target}\nmy at = size.n",
            [
                ("size.n", n),
                ("size.power", power(n)),
                ("plan.minimum_n", start),
                ("plan.powers [at-1,at,at+1]", [power(i) for i in (n - 1, n, n + 1)]),
            ],
        )

    cases = []
    for alpha, d, n, m in [
        (0.05, 0.2, 5, 9),
        (0.01, -0.6, 40, 90),
        (0.1, 0.05, 700, 369),
        (0.001, 0.7, 80, 60),
    ]:
        cases += [
            (f"t_power({alpha},{d},1,{n})", t_test(alpha, n, 0, d)),
            (f"two_sample_t_power({alpha},{d},1,{n},{m})", t_test(alpha, n, m, d)),
            (f"normal_power({alpha},{d},1,{n})", normal(alpha, n, d)),
        ]
    for a, b, ncp in [(1.5, 3.5, 0.1), (3, 15, 10), (10, 1000, 100)]:
        cases += [(f"f_power 0.05 {a} {b} {ncp}", stats.ncf.sf(stats.f.isf(0.05, a, b), a, b, ncp))]
    suite.run(["::power"], "", cases)
    if use_statsmodels:
        from statsmodels.stats.power import TTestIndPower, TTestPower

        cases = []
        for n, m in [(10, 20), (20, 100), (60, 30), (100, 100)]:
            cases += [
                (f"t_power 0.05 1 2 {n}", TTestPower().power(0.5, n, 0.05)),
                (
                    f"two_sample_t_power 0.05 1 2 {n} {m}",
                    TTestIndPower().power(0.5, n, 0.05, ratio=m / n),
                ),
            ]
        suite.run(["::power"], "", cases)
    if use_r:
        pairs = []
        for n in (2, 5, 16, 34, 64):
            pairs += [
                (
                    f"t_power 0.05 0.5 1 {n}",
                    f"power.t.test(n={n},delta=.5,type='one.sample',strict=TRUE)$power",
                ),
                (
                    f"two_sample_t_power 0.05 0.5 1 {n} {n}",
                    f"power.t.test(n={n},delta=.5,strict=TRUE)$power",
                ),
                (
                    f"proportion_power 0.05 0.3 0.4 {n}",
                    f"power.prop.test(n={n},p1=.3,p2=.4,strict=TRUE)$power",
                ),
                (
                    f"power_for_means 0.05 500 [120,130,140,150] {n}",
                    f"power.anova.test(n={n},groups=4,between.var=500/3,within.var=500)$power",
                ),
            ]
        got = suite.r_values([expr for _, expr in pairs])
        # R's pncf and pnct series stop earlier than the SciPy checks above.
        suite.run(
            ["::power"],
            "",
            [(expr, want) for (expr, _), want in zip(pairs, got, strict=True)],
            atol=2e-9,
        )

"""Location/scale-invariant normality tests and logarithmic Gaussian tails."""

import numpy as np
from scipy import stats


def log_gaussian(suite):
    z = np.array(
        [-1000, -100, -39, -37, -12, -8, -7.999, -1.25, 0, 1, 3.65, 7.999, 8, 9, 37, 40, 95, 1000]
    )
    for mu, scale in [(0, 1), (-4.5, 3.5)]:
        x = mu + scale * z
        f = stats.norm(loc=mu, scale=scale)
        setup = f"my x = {x.tolist()}"
        suite.run(
            ["::dist"],
            setup,
            [
                (f"x.map (log_pnorm {mu} {scale})", f.logcdf(x)),
                (f"x.map (log_snorm {mu} {scale})", f.logsf(x)),
            ],
            atol=0,
        )


def normality(suite, use_r, packages):
    rng = np.random.default_rng(244)
    inputs = [rng.normal(size=n) for n in (3, 4, 5, 6, 7, 8, 9, 11, 12, 19, 20, 21, 50, 89, 137)]
    inputs += [
        rng.chisquare(2, size=50),
        rng.uniform(size=97),
        rng.standard_t(4, size=47),
        rng.lognormal(sigma=2.0, size=33),
        np.array([1.0, 2.0, 3.0, 1.0, 3.0, 9.0, 4.0, 2.0, 1.0, 3.0]),
    ]
    for x in inputs:
        check_sample(suite, x, use_r, packages)


def check_sample(suite, x, use_r, packages):
    n = len(x)
    setup = f"my x = {x.tolist()}\n"
    cases = []
    functions = ["shapiro.test"] if use_r else []
    outputs = ["sw"]

    def add(name, fun, ref=None):
        nonlocal setup
        setup += f"my {name} = x.{fun}\n"
        if ref is not None:
            cases.extend([(f"{name}.statistic", ref.statistic), (f"{name}.p_value", ref.pvalue)])

    add("sw", "shapiro_wilk", stats.shapiro(x))
    if n >= 5:
        add("kurt", "kurtosis_test", stats.kurtosistest(x))
        if packages:
            add("sf", "shapiro_francia")
            functions.append("nortest::sf.test")
            outputs.append("sf")
    if n >= 8:
        add("skew", "skew_test", stats.skewtest(x))
        add("both", "normal_test", stats.normaltest(x))
        if packages:
            add("ad", "anderson_normal")
            add("cvm", "cvm_normal")
            functions.extend(["nortest::ad.test", "nortest::cvm.test"])
            outputs.extend(["ad", "cvm"])
    if use_r:
        raw = ",".join(map(str, x))
        expr = ",".join(f"unlist({fn}(x)[1:2])" for fn in functions)
        ref = suite.r_values([f"local({{x<-c({raw}); c({expr})}})"])
        for i, name in enumerate(outputs):
            cases += [(f"{name}.statistic", ref[2 * i]), (f"{name}.p_value", ref[2 * i + 1])]
    suite.run(["::methods"], setup, cases)


def normality_grid(suite, use_r, packages):
    # Upper sample size supported by both Shapiro tests. Compare tiny
    # probabilities with zero absolute tolerance.
    n = 5000
    x = np.arange(1, n + 1) / n
    ref = stats.shapiro(x)
    setup = "my x = (1..5000).fold []: \\a i -> a+[i/5000.0]\nmy sw = shapiro_wilk x\n"
    cases = [("sw.statistic", ref.statistic), ("sw.p_value", ref.pvalue)]
    if use_r:
        w, p = suite.r_values(["unlist(shapiro.test(seq_len(5000)/5000)[1:2])"])
        cases.extend([("sw.statistic", w), ("sw.p_value", p)])
    if packages:
        setup += "my sf = shapiro_francia x\n"
        w, p = suite.r_values(["unlist(nortest::sf.test(seq_len(5000)/5000)[1:2])"])
        cases.extend([("sf.statistic", w), ("sf.p_value", p)])
    suite.run(["::normality"], setup, cases, atol=0)

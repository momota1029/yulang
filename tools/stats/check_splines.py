"""Reusable bases, extrapolation and derivative intervals with SciPy and R."""

import numpy as np
from scipy import interpolate, stats


def column_bases(suite):
    knots = np.array([-2, -1.5, 1, 3, 6])
    x = np.array([-2.3, -2, -1.5, -0.8, 0.9, 1, 2.9, 5, 6, 6.2])
    for degree in (1, 2, 3, 5):
        augmented = np.pad(knots, degree, mode="edge")
        width = len(augmented) - degree - 1
        spline = interpolate.BSpline(augmented, np.eye(width), degree)
        cases = [
            (f"bspline_weights {degree} knots x", spline(x)),
            ("basis_rows b x", spline(x)[:, 1:]),
            ("b.width", width - 1),
            ("reconstruct (basis_step b) rows", x[:, None]),
        ]
        for order in range(1, degree + 1):
            cases.append((f"basis_derivatives {order} b x", spline(x, nu=order)[:, 1:]))
        cases.append((f"basis_derivatives {degree + 1} b x", np.zeros((len(x), width - 1))))
        suite.run(
            ["::splines", "::features"],
            f"""
my x = {x.tolist()}
my knots = {knots.tolist()}
my b = bspline_basis {degree} knots
my rows = {x[:, None].tolist()}
""",
            cases,
            atol=4e-11,
        )
    for nodes in (knots, np.array([-2, 6]), knots + 1e8):
        offset = nodes[0] + 2
        points = x + offset
        cardinal = interpolate.CubicSpline(
            nodes, np.eye(len(nodes))[:, 1:], axis=0, bc_type="natural"
        )
        cases = [
            ("reconstruct (basis_step b) rows", points[:, None]),
            ("basis_rows b nodes", np.eye(len(nodes))[:, 1:]),
        ]
        for order in range(5):
            expected = natural_at(cardinal, points, order)
            cases.append((f"basis_derivatives {order} b x", expected))
        suite.run(
            ["::features", "::splines"],
            f"""
my x = {points.tolist()}
my rows = {points[:, None].tolist()}
my nodes = {nodes.tolist()}
my b = natural_spline nodes
""",
            cases,
            atol=4e-11,
        )
    orthogonal_columns(suite)
    curve_fit(suite)


def natural_at(cardinal, x, order):
    boundary = x.clip(cardinal.x[0], cardinal.x[-1])
    val = cardinal(boundary, nu=order)
    if order == 0:
        val += (x - boundary)[:, None] * cardinal(boundary, 1)
    elif order > 1:
        val[x != boundary] = 0
    return val


def orthogonal_columns(suite):
    xs = np.r_[np.arange(1, 20), 2, 7, 11]
    u = np.array([-1, 1, 3, 4, 7, 12, 14, 21])
    degree = 5
    # Vandermonde QR, with positive leading coefficients.
    v = np.polynomial.polynomial.polyvander((xs - 10) / 10, degree)
    q, r = np.linalg.qr(v)
    sign = np.sign(r.diagonal())
    coef = np.linalg.inv(r) * sign
    for shift in (0, 10**12):
        cases = [("basis_rows basis x", (q * sign)[:, 1:])]
        for order in range(4):
            deriv = np.polynomial.polynomial.polyder(coef, m=order, scl=0.1, axis=0)
            expected = np.polynomial.polynomial.polyval((u - 10) / 10, deriv).T
            cases.append((f"basis_derivatives {order} basis test", expected[:, 1:]))
        suite.run(
            ["::splines"],
            f"""
my x = {(xs + shift).tolist()}
my test = {(u + shift).tolist()}
my basis = orthogonal_poly {degree} x
""",
            cases,
        )


def curve_fit(suite):
    x = np.linspace(-0.8, 2.8, 32)
    y = 2 * np.cos(x) + np.random.default_rng(103).normal(scale=0.2, size=len(x))
    test = np.linspace(-1.2, 3.2, 15)
    knots = np.quantile(x, np.linspace(0, 1, 5))
    basis = interpolate.CubicSpline(knots, np.eye(len(knots))[:, 1:], axis=0, bc_type="natural")
    design = np.column_stack([np.ones(len(x)), basis(x)])
    beta, rss, *_ = np.linalg.lstsq(design, y, rcond=None)
    df = len(x) - len(beta)
    sigma = np.sqrt(rss[0] / df)
    cov = np.linalg.inv(design.T @ design) * sigma**2
    cases = [
        ("b.breaks", knots),
        ("m.coefficients", beta),
        ("m.stderr", np.sqrt(cov.diagonal())),
        ("m.sigma", sigma),
        ("m.fitted", design @ beta),
        ("m.residuals", y - design @ beta),
    ]
    for name, order, extra in [("mu", 0, 0), ("pred", 0, sigma**2), ("slope", 1, 0)]:
        rows = np.column_stack([np.full(len(test), 1 - order), natural_at(basis, test, order)])
        se = np.sqrt(np.diag(rows @ cov @ rows.T) + extra)
        center = rows @ beta
        width = stats.t.ppf(0.975, df) * se
        cases.extend(
            [
                (f"{name}.estimate", center),
                (f"{name}.stderr", se),
                (f"{name}.lower", center - width),
                (f"{name}.upper", center + width),
            ]
        )
    suite.run(
        ["::methods"],
        f"""
my x = {x.tolist()}
my y = {y.tolist()}
my test = {test.tolist()}
my b = x.natural_spline_df 4
my m = b.curve_regression x y
my mu = m.mean_interval 0.95 test
my pred = m.prediction_interval 0.95 test
my slope = m.slope_interval 0.95 test
""",
        cases,
    )


def r_splines(suite):
    x = [1, 2, 2, 3, 4, 5, 6, 8, 9, 10]
    y = [2, 4, 3, 5, 7, 8, 4, 6, 7, 9]
    test = [0, 1, 3, 5, 7, 10, 12]
    common = f"x=c({str(x)[1:-1]});y=c({str(y)[1:-1]});z=c({str(test)[1:-1]});"
    for target, source, width in [
        ("orthogonal_poly 3 x", "poly(x,3)", 3),
        ("bspline_df 3 5 x", "splines::bs(x,df=5)", 5),
        ("natural_spline_df 4 x", "splines::ns(x,df=4)", 4),
    ]:
        # ns and the cardinal basis span the same space but use different coordinates.
        reference = suite.r_values(
            [
                "local({" + common + f"B={source};Z=suppressWarnings(predict(B,z));"
                "c(t(Z), cbind(1,Z)%*%lm.fit(cbind(1,B),y)$coefficients)})"
            ]
        )
        size = width * len(test)
        cases = [("m.predict z", reference[size:])]
        if not target.startswith("natural"):
            cases.append(("basis_rows basis z", np.reshape(reference[:size], (-1, width))))
        suite.run(
            ["::splines"],
            f"my x = {x}\nmy z = {test}\nmy basis = {target}\nmy m = curve_regression basis x {y}\n",
            cases,
        )

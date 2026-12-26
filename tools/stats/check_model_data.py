"""Model frames preserve row IDs, training contrasts, header order and product blocks."""

import json

import numpy as np
from scipy import stats


def _references(x, y, widths):
    a = np.column_stack((np.ones(len(y)), x))
    b = np.linalg.lstsq(a, y, rcond=None)[0]
    residual = y - a @ b
    df = len(y) - len(b)
    mse = residual @ residual / df
    sequential = []
    partial = []
    start = 1

    def fitted(v):
        return v @ np.linalg.lstsq(v, y, rcond=None)[0]

    for w in widths:
        stop = start + w
        sequential.append(np.sum((fitted(a[:, :stop]) - fitted(a[:, :start])) ** 2) / w / mse)
        reduced = np.delete(a, np.arange(start, stop), axis=1)
        partial.append(np.sum((a @ b - fitted(reduced)) ** 2) / w / mse)
        start = stop
    return b, a @ b, df, sequential, partial


def frame_matrices(suite):
    rng = np.random.default_rng(271)
    x = rng.normal(size=48)
    y = 2 * x + rng.normal(size=len(x))
    z = rng.normal(size=len(x))
    groups = np.tile(["B", "A", "C"], 16)
    sides = np.tile(["L", "R"], 24)
    train = [["response", "group", "x", "side", "z"]]
    train += [
        [str(v), g, str(t), s, str(w)] for v, g, t, s, w in zip(y, groups, x, sides, z, strict=True)
    ]
    train[7][2] = "NA"
    train[9][3] = ""
    train[22][0] = "NA"
    train[22][1] = "missing outcome only"
    train[35][1] = "NA"
    train[-1][0] = "NA"
    keep = np.delete(np.arange(len(x)), [6, 8, 21, 34, 47])
    test = [
        ["x", "side", "z", "group"],
        ["2", "R", "1", "C"],
        ["-2", "R", "NA", "A"],
        ["0", "L", "3", "B"],
    ]
    example = f"""
my t = {json.dumps(train)}
my test = {json.dumps(test)}
my imputer = t.fit_imputer_at mean [4,2]
my partial = t.complete_rows_at [4,2]
"""
    mask = x.copy()
    mask[6] = 0
    suite.run(
        ["", "::methods"],
        example,
        [
            ("(t.numeric_column_at 2).values", mask),
            ("t.required_column_at 4", z),
            ("partial.indices", np.delete(np.arange(len(x)), 6)),
            ("partial.rows", np.delete(np.column_stack((z, x)), 6, axis=0)),
            ("imputer.fill", [z.mean(), np.delete(x, 6).mean()]),
            ("imputer.impute_rows test", [[1, 2], [z.mean(), -2], [3, 0]]),
            ("(t.select_columns_at [4,0]).required_column_at 0", z),
        ],
    )
    for treatment in [True, False]:
        first = (
            np.array([[0, 0], [1, 0], [0, 1]])
            if treatment
            else np.array([[1, 0], [0, 1], [-1, -1]])
        )
        second = np.array([0, 1]) if treatment else np.array([1, -1])

        def features(u, v, g, s, first=first, second=second):
            group = first[g]
            side = second[s]
            return np.column_stack([u, v, group, side, group * side[:, None], v[:, None] * group])

        matrix = features(z, x, np.arange(len(x)) % 3, np.arange(len(x)) % 2)[keep]
        new = features(np.array([1, 3]), np.array([2, 0]), [2, 0], [1, 0])
        widths = [1, 1, 2, 1, 2, 2]
        coef, fitted, df, seq, partial = _references(matrix, y[keep], widths)
        restored = np.zeros(len(x))
        restored[keep] = fitted
        learner = "model_frame" if treatment else "contrasted_frame coding"
        program = (
            example
            + f"""
my coding j k = sum_contrasts k
my base = t.{learner} 0 [4,2] [1,3]
my m = (base.interact 1 3).interact 2 1
my fit = m.fit lm
my aligned = m.aligned fit.fitted
my p = m.predict_on (as_predictor fit) test
my seq = m.sequential_tests
my adj = m.partial_tests
"""
        )
        suite.run(
            ["::methods", "::model", "::design", "::prediction", ""],
            program,
            [
                ("m.indices", keep),
                ("m.y", y[keep]),
                ("m.rows", matrix),
                ("m.design.width", matrix.shape[1]),
                ("m.design.blocks[4]", [5, 6]),
                ("m.design.products", [[2, 4], [3, 4], [1, 2], [1, 3]]),
                ("m.design.terms[5]", [2, 1]),
                ("fit.coefficients", coef),
                ("fit.fitted", fitted),
                ("aligned.values", restored),
                ("aligned.observed", fitted),
                ("aligned.missing_count", 5),
                ("(m.transform test).rows", new),
                ("p.indices", [0, 2]),
                ("p.values", coef[0] + new @ coef[1:]),
                ("seq.df", widths),
                ("seq.statistic", seq),
                ("seq.p_value", stats.f.sf(seq, widths, df)),
                ("adj.statistic", partial),
                ("adj.p_value", stats.f.sf(partial, widths, df)),
                ("adj.residual_df", df),
            ],
        )
        # The typed path shares the references, including the two product
        # blocks and the test table's permuted headers and missing row.
        typed_learner = "model_sample" if treatment else "model_contrasts coding"
        typed = f"""
my train = typed_frame [float_type,str_type,float_type,str_type,float_type] {json.dumps(train)}
my test = typed_frame [float_type,str_type,float_type,str_type] {json.dumps(test)}
my coding j k = sum_contrasts k
my base = train.{typed_learner} 0 [4,2] [1,3]
my m = (base.interact 1 3).interact 2 1
my fit = m.fit lm
my model = as_predictor fit
my p = test.predict_using model m.design
my out = test.with_column: test.prediction_column "estimate" model m.design
"""
        expected = coef[0] + new @ coef[1:]
        suite.run(
            ["::dataframe", "::frame_model", "::model", "::design", "::prediction"],
            typed,
            [
                ("m.indices", keep),
                ("m.y", y[keep]),
                ("m.rows", matrix),
                ("fit.coefficients", coef),
                ("fit.fitted", fitted),
                ("(test.design_for m.design).rows", new),
                ("p.indices", [0, 2]),
                ("p.values", expected),
                ("(out.floats 4).filled (-1.0)", [expected[0], -1, expected[1]]),
            ],
        )


def r_model_frame(suite):
    # Vitamin C supplement by dose, using the observed order VC then OJ.
    data = suite.r_values(["with(ToothGrowth,c(len,dose,as.integer(supp=='OJ')))"])
    y, x, g = np.array(data).reshape(3, -1)
    raw = [["len", "supp", "dose"]] + [
        [str(a), "OJ" if i else "VC", str(b)] for a, b, i in zip(y, x, g, strict=True)
    ]
    ref = suite.r_values(
        [
            """local({
        d=transform(ToothGrowth,supp=relevel(supp,ref="VC"))
        m=lm(len~dose*supp,d)
        c(coef(m),fitted(m),anova(m)[1:3,"F value"],model.matrix(m)[,4])
    })"""
        ]
    )
    checks = [
        ("fit.coefficients", ref[:4]),
        ("fit.fitted", ref[4:64]),
        ("s.sequential_tests.statistic", ref[64:67]),
        ("s.rows.map (\\v -> v[2])", ref[67:]),
    ]
    table = json.dumps(raw)
    suite.run(
        ["::methods", "::model"],
        f"""
my t = {table}
my s = (t.model_frame 0 [2] [1]).interact 2 1
my fit = s.fit lm
""",
        checks,
    )
    suite.run(
        ["::dataframe", "::frame_model", "::model"],
        f"""
my t = typed_frame [float_type,str_type,float_type] {table}
my s = (t.model_sample 0 [2] [1]).interact 2 1
my fit = s.fit lm
""",
        checks,
    )

"""Column intersections, local ranks and the difference between absent and zero."""

import json

import numpy as np
from scipy import stats

NAMES = ("covariance", "pearson", "spearman", "kendall")


def _check(suite, data, estimates):
    header = [f"x{i}" for i in range(data.shape[1])]
    rows = [["" if np.isnan(x) else str(x) for x in row] for row in data]
    ok = np.isfinite(data).astype(int)
    table = json.dumps([header, *rows])
    setup = [
        f"my cols = t.numeric_columns_at {list(range(len(header)))}",
        r"my flag row = row.map: \b -> if b: 1 else: 0",
    ]
    cases = []
    for name, target in zip(NAMES, estimates, strict=True):
        setup.append(f"my m_{name} = cols.pairwise_{name}")
        cases.extend(
            [
                (f"m_{name}.n", ok.T @ ok),
                (f"m_{name}.present.map flag", np.isfinite(target).astype(int)),
                (f"m_{name}.values", np.where(np.isnan(target), 0.0, target)),
            ]
        )
    body = "\n".join(setup)
    schema = "[" + ",".join(["float_type"] * len(header)) + "]"
    suite.run(["::methods"], f"my t = {table}\n{body}", cases)
    suite.run(["::methods", "::dataframe"], f"my t = typed_frame {schema} {table}\n{body}", cases)


def masked_pairs(suite):
    rng = np.random.default_rng(811)
    for n, p in [(1, 3), (5, 5), (27, 7), (32, 1)]:
        data = rng.integers(-4, 5, size=(n, p)).astype(float)
        data[rng.random((n, p)) < 0.25] = np.nan
        if p > 2:
            data[:, 0] = np.nan
            data[0, 1] = 5
            data[1:, 1] = np.nan
            data[:, 2] = 2
        result = np.full((4, p, p), np.nan)
        for i in range(p):
            for j in range(p):
                both = np.isfinite(data[:, [i, j]]).all(axis=1)
                if both.sum() < 2:
                    continue
                x, y = data[both, i], data[both, j]
                result[0, i, j] = np.cov(x, y)[0, 1]
                if np.ptp(x) and np.ptp(y):
                    result[1, i, j] = stats.pearsonr(x, y).statistic
                    result[2, i, j] = stats.spearmanr(x, y).statistic
                    result[3, i, j] = stats.kendalltau(x, y).statistic
        _check(suite, data, result)


def pandas_pairs(suite):
    import pandas as pd

    rng = np.random.default_rng(337)
    data = np.round(rng.normal(size=(45, 5)), 1)
    data[rng.random(data.shape) < 0.18] = np.nan
    frame = pd.DataFrame(data)
    targets = [frame.cov().to_numpy()]
    targets.extend(frame.corr(method=name).to_numpy() for name in NAMES[1:])
    _check(suite, data, targets)


def r_pairs(suite):
    # airquality, all 153 days, in a different order from the data frame.
    exprs = ["{z <- airquality[,c(4,1,2,3)]; as.vector(t(z))}"]
    exprs += ['as.vector(cov(z, use="pairwise.complete.obs"))']
    exprs += [f'as.vector(cor(z, use="pairwise.complete.obs", method="{m}"))' for m in NAMES[1:]]
    values = np.array(suite.r_values([f"ifelse(is.na(a <- {expr}), NaN, a)" for expr in exprs]))
    _check(suite, values[:-64].reshape(-1, 4), values[-64:].reshape(4, 4, 4))

"""Table preparation and held-out predictions. pandas and sklearn are optional."""

import ast
import csv
import io
import json
import subprocess

import numpy as np


def run(suite, program):
    result = subprocess.run(
        [suite.binary, "run"],
        input=program,
        text=True,
        capture_output=True,
        check=False,
        timeout=60,
    )
    if result.returncode:
        raise RuntimeError(f"{result.stderr}\n{program[:1600]}")
    return result.stdout


def partitions(suite):
    keys = ["a"] * 23 + ["b"] * 7 + ["c"] * 9 + ["日"] + ["e"] * 2 + [""] * 5
    rng = np.random.default_rng(135)
    rng.shuffle(keys)
    n = len(keys)
    setup = f"my keys = {json.dumps(keys, ensure_ascii=False)}\n"
    cases = []
    for k in (2, 3, 5, 6):
        cases += [
            f"(stratified_folds 81 {k} keys).values",
            f"(group_folds 81 {k} keys).values",
        ]
    cases += [f"(train_test_split 52 7 {n}).{s}" for s in ("train", "test")]
    program = "use std::stats::validation::*\n" + setup + "".join(f"say: {s}\n" for s in cases)
    arrays = [np.array(ast.literal_eval(s)) for s in run(suite, program).splitlines()]
    for j, k in enumerate((2, 3, 5, 6)):
        stratified, grouped = arrays[2 * j : 2 * j + 2]
        for ids in (stratified, grouped):
            if len(ids) != n or set(ids) != set(range(k)):
                raise AssertionError(f"invalid fold coverage {k}: {ids}")
        if np.ptp(np.bincount(stratified)) > 1:
            raise AssertionError("unbalanced fold sizes")
        for key in set(keys):
            mask = np.array(keys) == key
            if np.ptp(np.bincount(stratified[mask], minlength=k)) > 1:
                raise AssertionError(f"unbalanced stratum {k} {key}")
            if len(set(grouped[mask])) != 1:
                raise AssertionError(f"leaked group {k} {key}")
    train, test = arrays[-2:]
    if len(test) != 7 or sorted([*train, *test]) != list(range(n)):
        raise AssertionError(f"bad partition {train} {test}")
    suite.count += len(cases)
    suite.run(
        ["::validation"],
        "my split = time_splits 4 3 2 20",
        [
            *[(f"split.train[{j}]", list(range(6 + j * 3))) for j in range(4)],
            ("split.test", [list(range(i, i + 3)) for i in range(8, 20, 3)]),
        ],
    )


def tables(suite):
    import pandas as pd

    left = pd.DataFrame(
        {"v": ["春,\n秋", ' "夏" ', "b", "c", "", "d"], "k": ["2", "梨", "2", "", "x", "NA"]}
    )
    right = pd.DataFrame(
        {"k": ["梨", "2", "y", "2", "NA", ""], "w": ["e", "f", "g", "h", "i", "j"]}
    )

    def source(df):
        text = df.to_csv(index=False, quoting=csv.QUOTE_ALL)
        return 'delimited ",": builtin::bytes_to_utf8_lossy ' + str(list(text.encode()))

    setup = f"""use std::stats::frame::*
use std::stats::table::*
my a = {source(left)}
my b = {source(right)}
"""
    joined = left.merge(right, on="k", how="left")
    only_right = right.loc[~right.k.isin(left.k)].reindex(columns=joined.columns)
    for expr, expected in [
        ("a", left),
        ('inner_join "k" a b', left.merge(right, on="k", how="inner")),
        ('left_join "k" a b', joined),
        ('full_join "k" a b', pd.concat([joined, only_right])),
        ('semi_join "k" a b', left[left.k.isin(right.k)]),
        ('anti_join "k" a b', left[~left.k.isin(right.k)]),
        ('distinct_rows ["k"] a', left.drop_duplicates("k")),
    ]:
        text = run(suite, setup + f'say: format_delimited ",": {expr}\n')
        got = list(csv.reader(io.StringIO(text.removesuffix("\n"))))
        want = [list(expected.columns), *expected.fillna("").values.tolist()]
        if got != want:
            raise AssertionError(f"{expr} {got} != {want}")
        suite.count += 1


def imputation(suite):
    import pandas as pd
    from sklearn.impute import SimpleImputer
    from sklearn.linear_model import LinearRegression
    from sklearn.model_selection import PredefinedSplit, cross_val_predict
    from sklearn.pipeline import make_pipeline

    data = pd.DataFrame(
        {
            "x": [None, 3, 4, None, None, 11, 8, None, None, 9, None, 4, None],
            "y": [3, None, 8, 4, 2, None, 6, None, 13, 3, 2, 6, 23],
        }
    )
    table = json.dumps([list(data.columns), *data.astype("string").fillna("NA").values.tolist()])
    mask = data.x.notna()
    setup = f"""my t = {table}
my col = numeric_column "x" t
my complete = complete_rows ["x","y"] t
my train = take_rows [0,1,2,3,4,5,6,7,8] t
my test = take_rows [9,10,11,12] t
"""
    cases = [
        ("missing_count col", (~mask).sum()),
        ("observed col", data.x.dropna().values),
        ("impute_mean col", data.x.fillna(data.x.mean()).values),
        ("impute_median col", data.x.fillna(data.x.median()).values),
        ("(forward_fill col).values", data.x.ffill().fillna(0).values),
        ("(backward_fill col).values", data.x.bfill().fillna(0).values),
        (
            "(interpolate_missing col).values",
            data.x.interpolate(limit_area="inside").fillna(0).values,
        ),
        ("complete.rows", data.dropna().values),
        ("complete.indices", data.dropna().index),
    ]
    typed = f"""
my d = typed_frame [int_type,float_type] {table}
my complete = d.complete_rows_at [0,1]
my train = d.take_rows [0,1,2,3,4,5,6,7,8]
my test = (d.take_rows [9,10,11,12]).select_columns_at [1,0]
"""
    typed_cases = [
        ("complete.rows", data.dropna().values),
        ("complete.indices", data.dropna().index),
    ]
    for stat in ["mean", "median"]:
        imp = SimpleImputer(strategy=stat).fit(data.iloc[:9])
        cases.append(
            (f'impute_rows(fit_imputer {stat} ["x","y"] train,test)', imp.transform(data.iloc[9:]))
        )
        typed += f"my fit_{stat} = train.fit_imputer_at {stat} [0,1]\n"
        expected = imp.transform(data.iloc[9:])
        typed_cases.extend(
            [
                (f"fit_{stat}.fill", imp.statistics_),
                (f"test.imputed_rows fit_{stat}", expected),
                (f"((test.imputed fit_{stat}).complete_rows_at [0,1]).rows", expected[:, ::-1]),
            ]
        )
    suite.run(["", "::table", "::frame", "::missing"], setup, cases)
    suite.run(["", "::dataframe"], typed, typed_cases)

    y = np.array([1, 5, 6, 7, 9, 4, 3, 7, 2, 9, 1, 5, 6])
    ids = np.arange(len(y)) % 3
    model = make_pipeline(SimpleImputer(strategy="median"), LinearRegression())
    predictions = cross_val_predict(model, data, y, cv=PredefinedSplit(ids))
    setup += f"""
my names = ["x","y"]
my rows = data_rows t
my fit_predict a b test =
    my training = [names]+a
    my imputer = fit_imputer median names training
    my fit = lm(impute_rows imputer training,b)
    predict fit: impute_rows imputer: [names]+test
my cv = cross_validate {ids.tolist()} fit_predict rmse rows {y.tolist()}
"""
    scores = [np.mean((predictions[ids == k] - y[ids == k]) ** 2) ** 0.5 for k in range(3)]
    results = [
        ("cv.predictions", predictions),
        ("cv.scores", scores),
        ("cv.mean", np.mean(scores)),
        ("cv.sd", np.std(scores, ddof=1)),
    ]
    suite.run(
        ["::frame", "::table", "::missing", "::model", "::metrics", "::validation", ""],
        setup,
        results,
    )
    # Pass positions through cross_validate. Only the training positions
    # can influence the per-fold medians, even with reordered test columns.
    suite.run(
        ["::dataframe", "::model", "::metrics", "::validation", ""],
        f"""
my d = typed_frame [int_type,float_type] {table}
my fit_predict a b test =
    my train = d.take_rows a
    my imp = train.fit_imputer_at median [0,1]
    my fit = lm (train.imputed_rows imp) b
    my held = (d.take_rows test).select_columns_at [1,0]
    predict fit (held.imputed_rows imp)
my cv = cross_validate {ids.tolist()} fit_predict rmse [..(0..<d.nrows)] {y.tolist()}
""",
        results,
    )

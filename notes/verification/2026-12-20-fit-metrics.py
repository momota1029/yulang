"""Check example 22 Firth, threshold and calibration reports on the rare-event table."""
import argparse
import ast
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile

import numpy as np
from scipy import optimize, special, stats


HERE = Path(__file__).resolve().parent
EXAMPLE = HERE.parents[1] / "examples/22_variable_fit.yu"


def firth_reference(data):
    # Solve the adjusted score directly, using diagonal elements of the
    # projector from a dense reduced QR. No line search or streaming state.
    features = data[:, :-2]
    center = features.mean(axis=0)
    scale = features.std(axis=0)
    x = np.column_stack([np.ones(len(data)), (features-center)/scale])
    y = data[:, -1]

    def score(b):
        mu = special.expit(x @ b)
        q, _ = np.linalg.qr(x * np.sqrt(mu*(1-mu))[:, None])
        leverage = np.sum(q*q, axis=1)
        return x.T @ (y - mu + leverage*(0.5-mu))

    result = optimize.root(score, np.zeros(x.shape[1]), tol=1e-12)
    if not result.success or np.max(np.abs(score(result.x))) > 1e-9:
        raise ArithmeticError(result.message)
    slopes = result.x[1:]/scale
    return np.r_[result.x[0] - center @ slopes, slopes]


def rare(binary, directory):
    generate = runpy.run_path(str(HERE / "2026-12-20-fit-stability.py"))["generate"]
    train, test = generate(directory)["rare"]
    ref = firth_reference(np.loadtxt(train, delimiter=","))
    cmd = [binary, "run", EXAMPLE, "--", train, test, "--firth", "--report"]
    out = subprocess.check_output(cmd, text=True, timeout=180)
    reread = subprocess.check_output([*cmd, "--reread"], text=True, timeout=180)
    if out != reread:
        raise AssertionError("different report after rereading")
    lines = out.splitlines()
    b = np.array(ast.literal_eval(lines[1].removeprefix("logistic ")))
    np.testing.assert_allclose(b, ref, atol=1e-8, rtol=1e-8)
    data = np.loadtxt(test, delimiter=",")
    y = data[:, -1].astype(int)
    prob = special.expit(b[0] + data[:, :-2] @ b[1:])
    brier = next(float(l.split()[1]) for l in lines if l.startswith("Brier "))
    np.testing.assert_allclose(brier, np.mean((prob-y)**2), rtol=1e-12)

    rows = [l.split() for l in lines if l.startswith("PR ")]
    if [int(row[2]) for row in rows] != list(range(100, -1, -1)):
        raise AssertionError("incorrect threshold grid")
    for row in rows:
        selected = prob >= int(row[2])/100
        true = int(y[selected].sum())
        if (int(row[4]), int(row[6])) != (int(selected.sum()), true):
            raise AssertionError(row)
        if selected.any():
            np.testing.assert_allclose(float(row[8]), true/selected.sum(), atol=1e-15)
        elif row[8] != "NA":
            raise AssertionError(row)
        np.testing.assert_allclose(float(row[10]), true/y.sum(), atol=1e-15)

    bins = np.minimum((10*prob).astype(int), 9)
    seen = []
    for row in (l.split() for l in lines if l.startswith("calibration ")):
        seen.append(int(row[2]))
        subset = bins == seen[-1]
        if int(row[4]) != subset.sum():
            raise AssertionError(row)
        np.testing.assert_allclose([float(row[6]), float(row[8])],
                                   [prob[subset].mean(), y[subset].mean()], atol=1e-14, rtol=1e-12)
    np.testing.assert_array_equal(seen, np.unique(bins))
    print(f"Firth max coefficient difference {np.max(np.abs(b-ref)):.3g}, Brier {brier:.9g}")
    print(f"checked {len(rows)} thresholds, occupied bins {len(seen)}")


def distributions(binary, directory):
    # Probe the actual functions on distribution inputs that need not arise
    # on any particular table. df = 0 is the example's normal limit.
    dfs = [0, 1, 2, 3, 13, 500, 4000, 100000000]
    values = [0., 1e-6, 0.1, 1., 2., 4., 8., 12., 20., 30., 35.]
    shutil.copyfile(EXAMPLE.with_name("fit_stats.yu"), directory / "fit_stats.yu")
    source = "use mod fit_stats::*\n"
    probe = directory / "tails.yu"
    probe.write_text(source + f"""
my probe() =
    for df in {dfs}:
        my mass = area df 0.0
        say: critical df mass
        for t in {values}:
            say: tail df mass t
probe()
""")
    out = subprocess.check_output([binary, "run", probe], text=True, timeout=120)
    actual = np.array([float(s) for s in out.splitlines()]).reshape(len(dfs), -1)
    expected = []
    for df in dfs:
        dist = stats.t(df) if df else stats.norm
        expected.append([dist.ppf(0.975), *(2*dist.sf(values))])
    np.testing.assert_allclose(actual[:, 0], np.array(expected)[:, 0], rtol=1e-10, atol=0)
    ratios = actual[:, 1:]/np.array(expected)[:, 1:]
    np.testing.assert_allclose(ratios, 1., rtol=1e-10, atol=0)
    print(f"checked {len(dfs)} quantiles and {ratios.size} tails, max relative error {np.max(abs(ratios-1)):.3g}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    binary = parser.parse_args().binary.resolve()
    with tempfile.TemporaryDirectory() as tmp:
        distributions(binary, Path(tmp))
        rare(binary, Path(tmp))

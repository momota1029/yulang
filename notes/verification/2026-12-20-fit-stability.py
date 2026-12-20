"""Reproduce the 2026-12-20 synthetic tables and check example 22 against NumPy."""
import argparse
import ast
from pathlib import Path
import subprocess
import tempfile

import numpy as np


EXAMPLE = Path(__file__).resolve().parents[2] / "examples/22_variable_fit.yu"


def generate(directory):
    # Keep the draw order and CSV precision of the supplied gen.py.
    rng = np.random.default_rng(20261220)
    n = 5000
    datasets = {}

    def labels(score):
        return (rng.random(n) < 1 / (1 + np.exp(-score))).astype(int)

    def write(name, x, y, label, formats):
        paths = []
        for part, rows in (("train", slice(0, 4000)), ("test", slice(4000, None))):
            path = directory / f"{name}-{part}.csv"
            with path.open("w", encoding="ascii", newline="\n") as out:
                for row, target, binary in zip(x[rows], y[rows], label[rows], strict=True):
                    fields = [format(v, f) for v, f in zip(row, formats, strict=True)]
                    print(*fields, f"{target:.6f}", int(binary), sep=",", file=out)
            paths.append(path)
        datasets[name] = paths

    age = rng.normal(55, 12, n).clip(18, 90).round(1)
    weight = rng.normal(62, 11, n).clip(35, 120).round(1)
    year = rng.integers(2012, 2026, n).astype(float)
    clearance = rng.normal(80, 22, n).clip(10, 160).round(1)
    score = -3 + .03 * (age - 55) - .02 * (clearance - 80)
    features = np.c_[age, weight, clearance]
    write("clinical", features, 1 + .02 * age + rng.normal(0, 1, n),
          labels(score), [".1f"] * 3)
    score += .1 * (year - 2018)
    write("year", np.c_[features, year], 1 + .02 * age + rng.normal(0, 1, n),
          labels(score), [".1f"] * 3 + [".0f"])

    # These original two tables have different responses and labels.
    mass = rng.normal(400, 80, n).round(2)
    c = 10 ** rng.uniform(-9, -6, n)
    score = -.5 + 1.5e6 * c
    write("molar", np.c_[mass, c], .002 * mass + 2e6 * c + rng.normal(0, .2, n),
          labels(score), [".2f", ".12f"])
    nm = np.round(c * 1e9, 3)
    write("nanomolar", np.c_[mass, nm], .002 * mass + .002 * nm + rng.normal(0, .2, n),
          labels(score), [".2f", ".3f"])

    exposed = (rng.random(n) < .1).astype(float)
    event = ((rng.random(n) < .03) & (exposed == 1)).astype(int)
    write("rare", np.c_[exposed, age], rng.normal(0, 1, n), event, [".0f", ".1f"])

    # Paired unit test. Both files represent exactly the same concentrations
    # on the input decimal grid. Draw the two outcomes only once.
    pm = rng.integers(1, 1001, n)
    y = .002 * mass + .001 * pm + rng.normal(0, .2, n)
    binary = labels(-.75 + .0015 * pm)
    write("low-mol", np.c_[mass, pm * 1e-12], y, binary, [".2f", ".12f"])
    write("low-nmol", np.c_[mass, pm * 1e-3], y, binary, [".2f", ".3f"])
    return datasets


def reference(train):
    # Use the printed numbers, mean and standard deviation, and a dense
    # least-squares solver independent of the example's triangular state.
    raw, response, label = train[:, :-2], train[:, -2], train[:, -1]
    center, scale = raw.mean(axis=0), raw.std(axis=0)
    x = np.c_[np.ones(len(raw)), (raw - center) / scale]

    def restore(b):
        slopes = b[1:] / scale
        return np.r_[b[0] - center @ slopes, slopes]

    linear = np.linalg.lstsq(x, response, rcond=None)[0]
    b = np.zeros(x.shape[1])
    for _ in range(50):
        prob = 1 / (1 + np.exp(-(x @ b)))
        w = np.sqrt(prob * (1 - prob))
        step = np.linalg.lstsq(x * w[:, None], (label - prob) / w, rcond=None)[0]
        b += step
        if np.max(np.abs(x @ step)) < 1e-12:
            return np.stack([restore(linear), restore(b)])
    raise ValueError("reference did not converge")


def run(yulang, name, paths):
    def execute(*flags):
        return subprocess.run([yulang, "run", EXAMPLE, "--", *paths, *flags],
                              capture_output=True, timeout=120, check=False)

    result = execute()
    if name == "rare":
        if result.returncode == 0 or b"did not converge after 25 passes" not in result.stderr:
            raise ValueError(f"unexpected result for separated groups: {result}")
        print("rare: no convergence after 25 updates")
        return None
    result.check_returncode()
    reread = execute("--reread")
    reread.check_returncode()
    if result.stdout != reread.stdout:
        raise ValueError(f"{name}: cached and reread outputs differ")

    lines = result.stdout.decode().splitlines()
    actual = np.array([ast.literal_eval(line.removeprefix(prefix))
                       for line, prefix in zip(lines[:2], ["linear ", "logistic "], strict=True)])
    train, test = [np.loadtxt(path, delimiter=",") for path in paths]
    expected = reference(train)
    np.testing.assert_allclose(actual, expected, rtol=1e-9, atol=1e-10)
    raw = np.c_[np.ones(len(test)), test[:, :-2]]
    fitted, score = (raw @ expected.T).T
    np.testing.assert_allclose(raw @ actual.T, raw @ expected.T, atol=1e-9, rtol=0)
    label = test[:, -1].astype(int)
    predicted = (score >= 0).astype(int)
    expected_counts = np.bincount(2 * label + predicted, minlength=4)
    counts = ast.literal_eval(lines[6].removeprefix("TN FP FN TP "))
    np.testing.assert_array_equal(counts, expected_counts)
    rmse = np.sqrt(np.mean((test[:, -2] - fitted) ** 2))
    loss = np.logaddexp(0, (1 - 2 * label) * score).mean()
    metrics = [float(lines[4].removeprefix("RMSE ")), float(lines[5].removeprefix("mean log loss "))]
    np.testing.assert_allclose(metrics, [rmse, loss], rtol=0, atol=1e-10)
    if len(lines) != 7 or lines[3] != f"test rows {len(test)}":
        raise ValueError("unexpected summary")
    err = np.max(np.abs(raw @ actual.T - raw @ expected.T))
    print(f"{name}: {lines[2]}, max prediction/logit error {err:.3g}, counts {counts}")
    return actual, metrics, counts


def reproduce(yulang, previous, datasets):
    for name, error in [
        ("year", b"did not converge after 25 passes"),
        ("low-mol", b"rank deficient or ill-conditioned design"),
        ("low-nmol", None),
    ]:
        old = subprocess.run([yulang, "run", previous, "--", *datasets[name]],
                             capture_output=True, timeout=120, check=False)
        if error is None:
            old.check_returncode()
        elif old.returncode == 0 or error not in old.stderr:
            raise ValueError(f"{name}: could not reproduce previous result: {old}")
    print("reproduced the previous convergence and rank failures")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("yulang", type=Path)
    parser.add_argument("--previous", type=Path, help="example 22 from ad4d936dd0")
    opts = parser.parse_args()
    yulang = opts.yulang.resolve()
    with tempfile.TemporaryDirectory() as tmp:
        tables = generate(Path(tmp))
        if opts.previous:
            reproduce(yulang, opts.previous, tables)
        results = {key: run(yulang, key, paths) for key, paths in tables.items()}

        # The new origin is a different training observation.
        train = tables["year"][0]
        train.write_bytes(b"".join(reversed(train.read_bytes().splitlines(keepends=True))))
        reverse = run(yulang, "year-reversed", tables["year"])
        for a, b in zip(reverse[:2], results["year"][:2], strict=True):
            np.testing.assert_allclose(a, b, atol=1e-10, rtol=1e-10)
        np.testing.assert_array_equal(reverse[2], results["year"][2])
    mol, nmol = results["low-mol"], results["low-nmol"]
    np.testing.assert_allclose(mol[0] / [1, 1, 1e9], nmol[0], atol=1e-10, rtol=1e-10)
    np.testing.assert_allclose(mol[1], nmol[1], atol=1e-10, rtol=0)
    np.testing.assert_array_equal(mol[2], nmol[2])
    print("paired units agree")


if __name__ == "__main__":
    main()

"""Independent checks for example 22: clustered scores and full-penalty profiles."""
import argparse
import ast
from pathlib import Path
import re
import runpy
import subprocess
import tempfile

import numpy as np
from scipy import optimize, special, stats


EXAMPLE = Path(__file__).resolve().parents[2] / "examples/22_variable_fit.yu"
PROFILE = r"logistic\[(\d+)\] profile CI95 \((\S+), (\S+)\) LR (\S+) p (\S+)"


def run(binary, *args):
    return subprocess.check_output([binary, "run", EXAMPLE, "--", *args],
                                   text=True, timeout=600)


def key_hash(key):
    h = 0
    for byte in key.encode():
        h = (h*257+byte) % 2147483647
    return h


def clustered(binary, directory):
    path = directory / "cluster.csv"
    rng = np.random.default_rng(928)
    # Repeated keys are interleaved. Two of the training keys start in
    # the same bucket. Repeat across several resizes, including omissions.
    keys = [f"P{i:03}" for i in range(1, 121)]
    slots = [key_hash(k) % 17 for k in keys[:10] if key_hash(k) % 5]
    assert len(set(slots)) < len(slots)
    admitted = []
    with path.open("w") as out:
        for visit in range(6):
            for i, key in enumerate(keys):
                x = int(rng.integers(-5, 5))
                z = (i % 4) - 2
                y = 2*x - z + (i % 9) + int(rng.integers(0, 7))
                b = int(rng.random() < special.expit(0.2*x - 0.5*z))
                if (visit + 5*i) % 29 == 0 or i == 2:
                    print(f"{key},NA,{z},{y},{b}", file=out)
                else:
                    print(f" {key},{x},{z},{y},{b}", file=out)
                    if key_hash(key) % 5:
                        admitted.append([i, 1, x, z, y, b])
    params = ["--group-split", path, "--cluster", "--drop-missing"]
    output = run(binary, *params)
    assert run(binary, *params, "--reread") == output
    data = np.asarray(admitted)
    labels, index = np.unique(data[:, 0], return_inverse=True)
    x = data[:, 1:-2]
    n, p = x.shape
    g = len(labels)
    assert f"clusters {g} train rows {n}\ncluster CR1S t df {g-1}" in output
    for model, y in [("linear", data[:, -2]), ("logistic", data[:, -1])]:
        if model == "linear":
            b = np.linalg.lstsq(x, y, rcond=None)[0]
            mu = x @ b
            w = np.ones(n)
        else:
            result = optimize.root(lambda b: x.T @ (special.expit(x @ b) - y), np.zeros(p))
            assert result.success
            b = result.x
            mu = special.expit(x @ b)
            w = mu*(1-mu)
        bread = np.linalg.inv(x.T @ (x*w[:, None]))
        grouped = np.zeros((g, p))
        np.add.at(grouped, index, x*(y-mu)[:, None])
        cov = (bread @ grouped.T @ grouped @ bread) * (g*(n-1)/((g-1)*(n-p)))
        se = np.sqrt(np.diag(cov))
        radius = stats.t.ppf(0.975, g-1)*se
        prob = 2*stats.t.sf(np.abs(b/se), g-1)
        pattern = model + r"\[\d+\] SE (\S+) CI95 \((\S+), (\S+)\) statistic (\S+) p (\S+)"
        actual = np.array(re.findall(pattern, output), dtype=float)
        expected = np.column_stack([se, b-radius, b+radius, b/se, prob])
        np.testing.assert_allclose(actual, expected, rtol=1e-8, atol=1e-10)
        print(model, n, g, "max SE error", np.max(np.abs(actual[:, 0]-se)))

    return admitted, output


def profiles(binary, directory, rare):
    # Fixed columns are retained in the determinant. Optimize directly
    # in the original coordinates using only the nuisance columns as
    # free variables, independent of the example's projected directions.
    train = directory / "separated.csv"
    train.write_text("2,1,0\n2,2,0\n2,4,0\n5,1,1\n5,2,1\n5,4,1\n")
    small = EXAMPLE.with_name("fit-train.csv")
    tables = [(train, train), (small, EXAMPLE.with_name("fit-test.csv"))]
    if rare:
        source = Path(__file__).with_name("2026-12-20-fit-stability.py")
        tables.append(runpy.run_path(str(source))["generate"](directory)["rare"])
    for data, test in tables:
        report = run(binary, data, test, "--profile")
        if data == train:
            assert run(binary, data, test, "--report", "--reread", "--profile") == report
        compare_profile(data, report)


def compare_profile(path, report):
    table = np.loadtxt(path, delimiter=",", ndmin=2)
    x = np.column_stack((np.ones(len(table)), table[:, :-2]))
    y = table[:, -1]
    p = x.shape[1]

    def deviance(b):
        eta = x @ b
        w = special.expit(eta)*special.expit(-eta)
        sign, logdet = np.linalg.slogdet(x.T @ (w[:, None]*x))
        if sign <= 0:
            return np.inf
        return 2*np.logaddexp(0, (1-2*y)*eta).sum() - logdet

    def minimum(objective, seed):
        fit = optimize.minimize(objective, seed, method="Powell",
                                options={"xtol": 1e-11, "ftol": 1e-13, "maxfev": 20000})
        if not fit.success:
            raise ArithmeticError(fit.message)
        return fit

    b = np.array(ast.literal_eval(report.splitlines()[1].removeprefix("logistic ")))
    best = minimum(deviance, np.zeros(p))
    np.testing.assert_allclose(b, best.x, atol=2e-6, rtol=2e-6)
    target = stats.chi2.ppf(0.95, 1)
    results = re.findall(PROFILE, report)
    assert [int(row[0]) for row in results] == list(range(p))
    errors = []
    for j, (_, low, high, lr, prob) in enumerate(results):
        def constrained(value):
            def objective(other):
                return deviance(np.insert(other, j, value))
            return minimum(objective, np.delete(best.x, j)).fun - best.fun

        null = max(constrained(0.0), 0.)
        np.testing.assert_allclose(float(lr), null, atol=2e-7, rtol=1e-8)
        np.testing.assert_allclose(float(prob), stats.chi2.sf(null, 1), atol=0, rtol=1e-6)
        assert float(low) < best.x[j] < float(high)
        for endpoint in [low, high]:
            errors.append(abs(constrained(float(endpoint))-target))
    assert max(errors) < 2e-7, errors
    print(path.name, "max endpoint LR error", max(errors))


def verify_clusters(ref, rows, output):
    """Enclose the two cluster sandwiches on the generated integer table."""
    arb, matrix = ref["arb"], ref["arb_mat"]
    n = len(rows)
    x = matrix([row[1:-2] for row in rows])
    p = x.ncols()
    ids = [row[0] for row in rows]
    g = len(set(ids))
    correction = arb(g)*(n-1)/((g-1)*(n-p))
    cutoff = ref["critical"](g-1)
    lines = output.splitlines()
    for model, col in [("linear", -2), ("logistic", -1)]:
        y = matrix([[row[col]] for row in rows])
        printed = next(line for line in lines if line.startswith(model+" ["))
        values = printed.split("[")[1].removesuffix("]").split(", ")
        if model == "linear":
            xt = x.transpose()
            inverse = (xt*x).inv()
            b = inverse*(xt*y)
            fitted = x*b
        else:
            b, inverse, _, _ = ref["logistic"](x, y, values)
            eta = x*b
            fitted = matrix([[1/(1+(-eta[i, 0]).exp())] for i in range(n)])

        # Sum raw scores, then form the full covariance in original units.
        grouped = {key: [arb(0) for _ in range(p)] for key in set(ids)}
        for i, key in enumerate(ids):
            residual = y[i, 0] - fitted[i, 0]
            for j in range(p):
                grouped[key][j] += x[i, j]*residual
        scores = matrix(list(grouped.values()))
        cov = (inverse*scores.transpose()*scores*inverse)*correction
        tests = [m for line in lines if (m := ref["LINE"].fullmatch(line)) and m[1] == model]
        assert [int(m[2]) for m in tests] == list(range(p))
        worst = arb(0)
        for j, m in enumerate(tests):
            se = cov[j, j].sqrt()
            if not se > 0:
                raise ArithmeticError("cluster standard error not separated from zero")
            estimate = b[j, 0]
            width = cutoff*se
            t = estimate/se
            expected = estimate, se, estimate-width, estimate+width, t, ref["student"](g-1, t)
            shown = (values[j], *m.groups()[2:])
            error = ref["compare"](f"{model}[{j}]", shown, expected, False)
            worst = worst.max(error)
        print(model, "cluster maximum scaled error bound", worst.str(5))


def verify_separation(ref, binary, directory):
    """Two rows with perfect separation have elementary constrained optima."""
    path = directory / "two-rows.csv"
    path.write_text("0,1,0\n1,2,1\n")
    output = run(binary, path, path, "--profile")
    estimates = output.splitlines()[1].split("[")[1].removesuffix("]").split(", ")
    arb = ref["arb"]
    z = arb(3).log()
    critical = 2*arb("0.95").erfinv()**2

    # For a success and its half-counts, the unique optimal logit is log(3).
    # At fixed slope the two logits are opposite. At fixed intercept
    # the second logit can always be set to log(3).
    def ll(t):
        return arb(3)/2*t - 2*(1+t.exp()).log()

    def endpoint(lr, center, sign):
        near, far = center, center + sign*32
        if not lr(near) < critical or not lr(far) > critical:
            raise ArithmeticError("cannot bracket profile endpoint")
        for _ in range(96):
            mid = (near+far)/2
            value = lr(mid)
            if value < critical:
                near = mid
            elif value > critical:
                far = mid
            else:
                raise ArithmeticError("inconclusive profile comparison")
        return near.union(far)

    tests = re.findall(PROFILE, output)
    assert [j for j, *_ in tests] == ["0", "1"]
    worst = arb(0)
    for j, center in enumerate([-z, 2*z]):
        def lr(t):
            return (2 if j == 0 else 4)*(ll(z) - ll(-t if j == 0 else t/2))

        null = lr(arb(0))
        expected = (center, endpoint(lr, center, -1), endpoint(lr, center, 1),
                    null, (null/2).sqrt().erfc())
        shown = (estimates[j], *tests[j][1:])
        fields = ("estimate", "lower", "upper", "LR", "p")
        error = ref["compare"](f"profile[{j}]", shown, expected, False, fields)
        worst = worst.max(error)
    print("two-row profile maximum scaled error bound", worst.str(5))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--rare", action="store_true")
    parser.add_argument("--intervals", action="store_true", help="also needs python-flint")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        binary = args.binary.resolve()
        rows, output = clustered(binary, Path(tmp))
        if args.intervals:
            source = Path(__file__).with_name("2026-12-20-fit-intervals.py")
            ref = runpy.run_path(str(source))
            ref["ctx"].prec = 256
            verify_clusters(ref, rows, output)
            verify_separation(ref, binary, Path(tmp))
        profiles(binary, Path(tmp), args.rare)

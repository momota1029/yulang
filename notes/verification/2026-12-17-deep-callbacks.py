"""Check handler selection and published rows across four to eight arrow inputs."""

import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import re
import subprocess
import tempfile

PRELUDE = """act ask:
    our get: () -> int
act log:
    our get: () -> int
our run(a:int,b:int,x:[_] _) = catch x:
    ask::get(), k -> run(a,b,k a)
    log::get(), k -> run(a,b,k b)
    v -> v
our expose (f: _ -> [_] _) = run(30,40,f 0)
our read i = ask::get() * 100 + log::get()
"""

PARENTS = {"ask", "log"}
# Keep the named pair and the glob distinct even though read uses only two parents.
GRANTS = {
    "n": ("", set()),
    "a": ("ask", {"ask"}),
    "l": ("log", {"log"}),
    "b": ("ask,log", PARENTS),
    "w": ("_", PARENTS),
}


def cases(stages):
    for grants in product(GRANTS, repeat=stages):
        # At depth eight, vary any two slots with globs elsewhere. Include
        # every constant sequence too. Depths four and six are exhaustive.
        if stages == 4 and grants.count("w") < 2 and len(set(grants)) > 1:
            continue
        yield grants


def program(grants, named):
    # Each x passes its argument to an a, which calls it again. A pair
    # of input crossings re-establishes x's protection for the next stage.
    definitions = []
    callee, client = "expose", "read"
    for i in reversed(range(len(grants))):
        x = f"x{i}"
        row, _ = GRANTS[grants[i]]
        param = f"({x}: _ -> [{row}] _)" if row else x
        if named or i == 0:
            definitions.append(f"our g{i} {param} = {x} {callee}")
            callee = f"g{i}"
        else:
            callee = rf"(\{param} -> {x} {callee})"
        client = rf"(\a{i} -> a{i} {client})"
    definitions.extend([f"our user() = g0 {client}", "say (run(7,8,user()))"])
    return PRELUDE + "\n".join(definitions) + "\n"


def expected(grants):
    allowed = PARENTS.intersection(*(GRANTS[g][1] for g in grants))
    ask = 30 if "ask" in allowed else 7
    log = 40 if "log" in allowed else 8
    return ask * 100 + log, PARENTS - allowed


OBSERVED = {
    ask * 100 + log: {name for name, outer in [("ask", ask == 7), ("log", log == 8)] if outer}
    for ask, log in product((7, 30), (8, 40))
}


def invoke(yulang, path, *args):
    try:
        result = subprocess.run(
            [yulang, *args, path], text=True, capture_output=True, timeout=10
        )
    except subprocess.TimeoutExpired as exc:
        return None, str(exc)
    if result.returncode:
        return None, f"{' '.join(args)} failed: {result.stdout} {result.stderr}"
    return result.stdout, None


def check_case(yulang, path, grants, counts):
    counts["cases"] += 1
    value, required = expected(grants)
    counts["pure"] += not required
    failures = []
    stdout, error = invoke(yulang, path, "run")
    observed = None
    if error:
        counts["run_errors"] += 1
        failures.append(error)
    else:
        if stdout != f"{value}\n":
            counts["wrong_value"] += 1
            failures.append(f"expected {value}, got {stdout!r}")
        observed = next((row for n, row in OBSERVED.items() if stdout == f"{n}\n"), None)

    # Inspect the scheme even when execution failed. Conversely, an
    # incorrect run must not become the oracle for the expected row.
    stdout, error = invoke(yulang, path, "check", "--types")
    match = re.search(r"^user: \(\) -> (?:\[([a-z, ]+)\] )?int$", stdout or "", re.M)
    if error or not match:
        counts["scheme_errors"] += 1
        failures.append(error or f"missing closed integer scheme: {stdout}")
        return failures
    actual = set(match[1].split(", ")) if match[1] else set()
    if not required and actual:
        counts["pure_wider"] += 1
    if not required <= actual:
        counts["missing_expected"] += 1
        failures.append(f"{match[0]} misses expected {sorted(required - actual)}")
    if actual - required:
        failures.append(f"{match[0]} has extra parents {sorted(actual - required)}")
    if observed is not None:
        if not observed <= actual:
            counts["missing_observed"] += 1
            failures.append(f"{match[0]} misses observed {sorted(observed - actual)}")
        counts["wider_observed"] += actual > observed
    return failures


def report(label, counts):
    print(
        f"{label}: {counts['cases']} cases, {counts['failed']} failed, "
        f"{counts['run_errors']} run errors, {counts['wrong_value']} wrong values, "
        f"{counts['scheme_errors']} scheme errors, "
        f"{counts['missing_expected']} missing expected, "
        f"{counts['missing_observed']} missing observed, "
        f"{counts['wider_observed']} wider than observed, "
        f"{counts['pure_wider']}/{counts['pure']} expected pure with extra effects",
        flush=True,
    )


def check(yulang, directory, replay):
    total = Counter()
    for stages, named in product((2, 3, 4), (True, False)):
        label = f"{'named' if named else 'inline'}-{2 * stages}"
        counts = Counter()
        for grants in cases(stages):
            path = directory / f"{label}-{''.join(grants)}.yu"
            source = program(grants, named)
            path.write_text(source, encoding="utf-8")
            failures = check_case(yulang, path, grants, counts)
            if failures:
                counts["failed"] += 1
                print(f"FAIL {path.name}: {'; '.join(failures)}\n{source}", flush=True)
        report(label, counts)
        total.update(counts)
    report("total", total)
    if total["failed"]:
        raise SystemExit(1)
    if replay:
        root = Path(__file__).resolve().parents[2]
        subprocess.run(
            [root / "lean/check-visibility.sh", *sorted(directory.glob("*.yu"))],
            check=True,
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("yulang", type=Path)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        check(args.yulang.resolve(), Path(folder), args.lean)

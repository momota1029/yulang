"""Run each recipe in isolation and compare with Python or base R."""

import argparse
import ast
import json
import math
import shutil
from pathlib import Path
import subprocess
import sys

from reference import answers

ROOT = Path(__file__).resolve().parent


def matches(got, want):
    if isinstance(want, list):
        return (isinstance(got, list) and len(got) == len(want)
                and all(matches(x, y) for x, y in zip(got, want)))
    if isinstance(want, float):
        return type(got) in (int, float) and math.isclose(
            got, want, rel_tol=1e-9, abs_tol=1e-11)
    return type(got) is type(want) and got == want


def verify(output, expected):
    if isinstance(expected, str):
        return output == expected
    if isinstance(expected, bool):
        return output == str(expected).lower()
    try:
        actual = ast.literal_eval(output)
    except (ValueError, SyntaxError):
        return False
    return matches(actual, expected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("yuami", help="path to the Yuami CLI")
    parser.add_argument("prefix", nargs="?", default="", help="topic or recipe prefix")
    args = parser.parse_args()
    if not shutil.which(args.yuami):
        parser.error(f"Yuami executable not found: {args.yuami}")
    scripts = {p.relative_to(ROOT).with_suffix("").as_posix(): p
               for p in sorted(ROOT.glob("*/*.yu"))}
    cases = {name: p for name, p in scripts.items() if name.startswith(args.prefix)}
    if not cases:
        parser.error("no matching recipes")
    expected = dict(answers)
    if cases.keys() - answers.keys() or not args.prefix:
        if not shutil.which("Rscript"):
            parser.error("Rscript is required for the R examples")
        run = subprocess.run(["Rscript", "--vanilla", ROOT / "reference.R"],
                             capture_output=True, text=True, timeout=30)
        if run.returncode:
            sys.exit(run.stderr)
        for line in run.stdout.splitlines():
            name, value = line.split("\t")
            if name in expected:
                sys.exit(f"duplicate answer for {name}")
            expected[name] = json.loads(value, parse_int=float)
        if expected.keys() != scripts.keys():
            sys.exit(f"unpaired examples: {sorted(expected.keys() ^ scripts.keys())}")
    failed = 0
    for name, path in cases.items():
        try:
            run = subprocess.run([args.yuami, "run", path], text=True,
                                 capture_output=True, timeout=30)
        except subprocess.TimeoutExpired:
            print(f"{name}: timed out", file=sys.stderr)
        else:
            actual = run.stdout.removesuffix("\n")
            if run.returncode == 0 and verify(actual, expected[name]):
                continue
            print(f"{name}: expected {expected[name]!r}, got {actual!r}", file=sys.stderr)
            if run.stderr:
                print(run.stderr, file=sys.stderr, end="")
        failed += 1
    print(f"{len(cases) - failed}/{len(cases)} recipes passed")
    return int(failed != 0)


if __name__ == "__main__":
    sys.exit(main())

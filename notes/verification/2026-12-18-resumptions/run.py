#!/usr/bin/env python3
"""Compare recursive Yulang programs, finite unfoldings, and a continuation model.

    python3 notes/verification/2026-12-18-resumptions/run.py target/debug/yulang

Keep generated sources and the complete report with --out DIRECTORY.
A type or execution failure in either form counts as a failure.
"""

import argparse
import csv
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from itertools import product
from pathlib import Path

import guards
import nested
import owners
import pick
import reply
import rotation

FAMILIES = {
    "rotation": 64,
    "guards": 360,
    "owners": 72,
    "pick": 24,
    "reply": 24,
    "nested": 48,
}


def cases(family):
    if family == "rotation":
        yield from rotation.examples()
    elif family == "guards":
        yield from product(
            guards.GUARDS,
            ("once", "left", "right", "twice", "post"),
            ("ab", "id"),
            ("after", "before", "both"),
        )
    elif family == "nested":
        yield from product(
            ("ask", "log"),
            ("f", "g"),
            ("swap", "same"),
            ("before", "after"),
            ("ask", "log", "guard"),
        )
    elif family == "owners":
        yield from product(
            ("same", "reverse", "drop"),
            ("keep", "switch"),
            ("once", "double"),
            ("get", "note", "both"),
            ("alpha", "beta"),
        )
    elif family == "pick":
        yield from product(
            ("all", "outer"),
            ("always", "later", "skip"),
            ("one", "two"),
            ("after", "before"),
        )
    elif family == "reply":
        yield from product(reply.REPLY, ("one", "two"), reply.SHAPE, (True, False))


def programs(family, args):
    if family == "rotation":
        values = [rotation.expected(n, *args[:-1]) for n in rotation.DEPTHS]
        versions = [rotation.source(*args, flat) for flat in (False, True)]
    elif family == "guards":
        values = [guards.oracle(*args, n) for n in (1, 2, 3)]
        versions = [guards.text(*args, flat, 3) for flat in (False, True)]
    elif family == "nested":
        values = [nested.model(*args, n) for n in nested.DEPTHS]
        versions = [nested.source(*args, flat) for flat in (False, True)]
    elif family == "owners":
        values = [owners.model(*args, n) for n in owners.DEPTHS]
        versions = [owners.program(*args, flat) for flat in (False, True)]
    elif family == "pick":
        values = [pick.model(*args, n) for n in (1, 2)]
        versions = [pick.source(*args, flat) for flat in (False, True)]
    elif family == "reply":
        values = [reply.predict(n, *args) for n in reply.DEPTHS]
        versions = [reply.program(*args, flat) for flat in (False, True)]
    return "".join(f"{v}\n" for v in values), versions


def check(args, directory):
    def run(path, *cmd):
        result = subprocess.run(
            [args.yulang, *cmd, path],
            capture_output=True,
            timeout=30,
            text=True,
            check=True,
        )
        return result.stdout

    def probe(case):
        family, inputs = case
        stem = "_".join(map(str, (family, *inputs)))
        expected, versions = programs(family, inputs)
        observed = []
        failures = []
        for flat, text in enumerate(versions):
            path = directory / (stem + ("-flat" if flat else "") + ".yu")
            path.write_text(text, encoding="utf-8")
            try:
                # The unfolding's entry declarations are test0 and observe0.
                if family == "rotation":
                    name = "0" if flat else ""
                    public = run(path, "check", "--types-full")
                    types = [
                        s
                        for s in public.splitlines()
                        if s.startswith((f"test{name}:", f"observe{name}:"))
                    ]
                    if types != [
                        f"test{name}: int -> [ask] int",
                        f"observe{name}: int -> int",
                    ]:
                        failures.append(f"{path.name} types: {types}")
                got = run(path, "run")
                if got != expected:
                    failures.append(f"{path.name} output")
                observed.append(repr(got))
            except subprocess.CalledProcessError as exc:
                observed.append(f"exit {exc.returncode}: {exc.stderr or exc.stdout}")
                failures.append(path.name)
            except subprocess.TimeoutExpired:
                observed.append("timeout")
                failures.append(path.name)
        return stem, repr(expected), *observed, ", ".join(failures)

    total = 0
    failed = 0
    families = FAMILIES if not args.group else [args.group]
    with (
        (directory / "report.tsv").open("w", newline="", encoding="utf-8") as file,
        ThreadPoolExecutor(args.jobs) as pool,
    ):
        writer = csv.writer(file, delimiter="\t", lineterminator="\n")
        writer.writerow(("case", "expected", "recursive", "unfolded", "failure"))
        for family in families:
            items = list(cases(family))
            if len(items) != FAMILIES[family] or len(set(items)) != len(items):
                raise ValueError(f"unexpected case count for {family}")
            for row in pool.map(probe, ((family, item) for item in items)):
                total += 1
                writer.writerow(row)
                if row[-1]:
                    failed += 1
                    print(*row, flush=True)
    print(f"{total} pairs, {failed} failed")
    return int(failed != 0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("yulang", type=Path)
    parser.add_argument("--out", type=Path)
    parser.add_argument("--group", choices=FAMILIES)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    args.yulang = args.yulang.resolve(strict=True)
    if args.out:
        args.out.mkdir(exist_ok=True, parents=True)
        return check(args, args.out)
    with tempfile.TemporaryDirectory() as folder:
        return check(args, Path(folder))


if __name__ == "__main__":
    raise SystemExit(main())

#!/usr/bin/env python3
"""Compare written type names in monomorphic enum payload declarations.

The ordinary type-name check must reject at the actual token even if no
constructor is used. Preserve existing lexical scopes, legal recursive and
forward type names, and correct programs with transparent type aliases.
The out-of-scope cases are comparison-only, not a specification of validity.
"""

import argparse
import json
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[3]
BAD = (
    ("bare", "enum e:\n    c missing\nsay 1"),
    ("list", "enum e:\n    c list missing\nsay 1"),
    ("record", "enum e:\n    c {x:missing}\nsay 1"),
    ("positional", "enum e:\n    c int missing\nsay 1"),
    ("value is not a type", "my missing=7\nenum e:\n    c missing\nsay 1"),
    ("private value", "mod o:\n    my missing=7\n    our enum e:\n        c missing\nsay 1"),
    ("foreign private type", "mod o:\n    my struct missing {n:int}\nmod p:\n    our enum e:\n        c missing\nsay 1"),
    ("utf8", "// 編集 🦋\nenum e:\n    c list missing\nsay 1"),
    ("arrow input", "enum e:\n    c (missing -> int)\nsay 1"),
    ("arrow output", "enum e:\n    c (int -> missing)\nsay 1"),
    ("from", "enum app_err:\n    path from missing\n    parse from parse_err"),
)
GOOD = (
    ("forward structure", "enum e:\n    c t\nstruct t {n:int}\nsay 1", "1"),
    ("forward enum", "enum e:\n    c t\nenum t:\n    z\nsay 1", "1"),
    ("recursive", "enum e:\n    c e\n    z\nsay 1", "1"),
    ("private type", "mod o:\n    my struct t {n:int}\n    our enum e:\n        c t\nsay 1", "1"),
    ("alias", "type t=int\nenum e:\n    c t\nsay: case e::c 7:\n    e::c n -> n", "7"),
    ("list alias", "type t=int\nenum e:\n    c list t\nsay 1", "1"),
    ("record", "enum e:\n    c {x:int}\nsay 1", "1"),
    ("positional", "enum e:\n    c int bool\nsay 1", "1"),
    ("parameterized", "enum e 'a:\n    c 'a\nsay 1", "1"),
    ("arrow valid", "enum e:\n    c (int -> int)\nsay 1", "1"),
    ("from declared", "enum path_err:\n    missing\nenum parse_err:\n    invalid\nenum app_err:\n    path from path_err\n    parse from parse_err\nsay 1", "1"),
)
BOUNDARY = (
    ("qualified missing", "enum e:\n    c absent::missing\nsay 1"),
    ("parameterized missing", "enum e 'a:\n    c missing\nsay 1"),
    ("error payload missing", "error e:\n    c missing\nsay 1"),
    ("error payload int", "error e:\n    c int\nsay 1"),
)


def execute(binary, source):
    results = []
    for args in (["check", "--types-full", "-"], ["--print-roots", "-"]):
        proc = subprocess.run(
            [str(binary), *args], cwd=ROOT, input=source, capture_output=True,
            text=True, timeout=30, env={**os.environ, "YULANG_CACHE": "off"},
        )
        results.append({"rc": proc.returncode, "out": proc.stdout, "err": proc.stderr})
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=lambda path: Path(path).resolve())
    parser.add_argument("--before", required=True, type=lambda path: Path(path).resolve())
    args = parser.parse_args()
    failures = []

    def record(name, category, source, before, candidate, ok):
        print(json.dumps({"name": name, "category": category, "source": source,
                          "before": before, "candidate": candidate, "ok": ok}), flush=True)
        if not ok:
            failures.append(name)

    for name, source in BAD:
        start = len(source[:source.rfind("missing")].encode("utf8"))
        diagnostic = f'<stdin>.yu:{start}..{start + 7}: Unknown("missing")'
        before = execute(args.before, source)
        candidate = execute(args.candidate, source)
        ok = all(row["rc"] == 0 for row in before) and all(
            row["rc"] != 0 and not row["out"] and diagnostic in row["err"]
            for row in candidate
        )
        record(name, "bad", source, before, candidate, ok)
    for name, source, expected in GOOD:
        before = execute(args.before, source)
        candidate = execute(args.candidate, source)
        record(name, "good", source, before, candidate,
               candidate == before and all(row["rc"] == 0 for row in candidate)
               and candidate[1]["out"] == expected + "\nrun roots [()]\n")
    for name, source in BOUNDARY:
        before = execute(args.before, source)
        candidate = execute(args.candidate, source)
        record(name, "boundary", source, before, candidate, before == candidate)
    total = len(BAD) + len(GOOD) + len(BOUNDARY)
    print(f"{total - len(failures)}/{total} cases passed: {failures}")
    raise SystemExit(bool(failures))


if __name__ == "__main__":
    main()

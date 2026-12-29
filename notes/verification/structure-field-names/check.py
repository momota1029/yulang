#!/usr/bin/env python3
"""Compare the declared names of fields of structures without type parameters.

The declaration must reject an unbound ordinary type name regardless of
whether its constructor is used. Compare full public types, output and
diagnostics of valid controls. General tuple and record field types
outside arrow endpoints, qualified/applied types and parameterized
declarations stay outside this targeted check.
"""

import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[3]
BAD = (
    ("record", "struct s {x:missing}\nsay 1"),
    ("only declaration", "struct s {x:missing}"),
    ("tuple", "struct s (missing)\nsay 1"),
    ("list", "struct s {x:list missing}\nsay 1"),
    ("array", "struct s {x:array missing}\nsay 1"),
    ("arrow result", "struct s {f: () -> missing}\nsay 1"),
    ("arrow input", "struct s {f: missing -> int}\nsay 1"),
    ("compound arrow", "struct s {f:(missing,int)->int}\nsay 1"),
    ("nominal", "type s with:\n    struct self {x:missing}\nsay 1"),
    ("value is not a type", "my missing=7\nstruct s {x:missing}\nsay 1"),
    ("utf8", "// 日本語 🦋\nstruct s {x:missing}\nsay 1"),
    ("foreign private", "mod o:\n    my struct missing {n:int}\n"
     "mod p:\n    our struct s {x:missing}\nsay 1"),
    ("deferred reply prepass", "act ask:\n    our get: () -> box\n"
     "struct box {v:int}\nstruct s {x:missing}\nsay 1"),
)
GOOD = (
    ("forward", "struct a {x:b}\nstruct b {x:int}\nsay 1", "1"),
    ("self", "struct a {x:a}\nsay 1", "1"),
    ("reply prepass", "act ask:\n    our get: () -> box\n"
     "struct box {v:int}\nstruct a {x:b}\nstruct b {x:int}\nsay 1", "1"),
    ("rank two", "struct s {f: 'a -> 'a}\nmy v=s {f: \\x -> x}\nsay: v.f 7", "7"),
    ("nominal", "type s with:\n    struct self {x:int}\nsay 1", "1"),
    ("own private", "mod p:\n    my struct t {n:int}\n    our struct s {x:t}\nsay 1", "1"),
    ("own forward", "mod p:\n    our struct s {x:t}\n    my struct t {n:int}\nsay 1", "1"),
    ("imported type", "mod p:\n    our struct t {n:int}\nmod q:\n"
     "    use band::p::t\n    our struct s {x:t}\nsay 1", "1"),
    ("alias", "type t=int\nstruct s {x:t}\nsay: (s {x:7}).x", "7"),
    ("tuple", "struct s (int)\nsay: (s(7)).0", "7"),
    ("parameterized", "struct s 'a {x:'a}\nsay 1", "1"),
    ("bundled path type", "use std::text::path::*\nstruct s {p:path}\nsay 1", "1"),
    ("bundled math type", "struct s {p:math}\nsay 1", "1"),
    ("reference annotation", "struct s {p: ref _ int}\nsay 1", "1"),
)
UNCHANGED = (
    ("parameterized declaration", "struct s 'a {x:missing}\nsay 1"),
    ("qualified field", "struct s {x:absent::missing}\nsay 1"),
    ("nested tuple field", "struct s {x:(missing,int)}\nsay 1"),
    ("nested record field", "struct s {x:{nested:missing}}\nsay 1"),
)


def execute(binary, *, source=None, path=None):
    target = str(path) if path is not None else "-"
    results = []
    for args in (["check", "--types-full", target], ["--print-roots", target]):
        proc = subprocess.run(
            [str(binary), *args], cwd=ROOT, input=source, capture_output=True,
            text=True, timeout=30, env={**os.environ, "YULANG_CACHE": "off"},
        )
        results.append({"rc": proc.returncode, "out": proc.stdout, "err": proc.stderr})
    return results


def reject_at(results, diagnostic):
    return all(row["rc"] != 0 and not row["out"] and diagnostic in row["err"]
               for row in results)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=lambda path: Path(path).resolve())
    parser.add_argument("--before", required=True, type=lambda path: Path(path).resolve())
    args = parser.parse_args()
    failures = []

    def record(name, source, before, candidate, ok):
        print(json.dumps({"name": name, "source": source, "before": before,
                          "candidate": candidate, "ok": ok}), flush=True)
        if not ok:
            failures.append(name)

    for name, source in BAD:
        start = len(source[:source.rfind("missing")].encode())
        diagnostic = f'<stdin>.yu:{start}..{start + 7}: Unknown("missing")'
        before = execute(args.before, source=source)
        candidate = execute(args.candidate, source=source)
        record(name, source, before, candidate,
               all(row["rc"] == 0 for row in before) and reject_at(candidate, diagnostic))
    for name, source, expected in GOOD:
        before = execute(args.before, source=source)
        candidate = execute(args.candidate, source=source)
        record(name, source, before, candidate,
               candidate == before and all(row["rc"] == 0 for row in candidate)
               and candidate[1]["out"] == expected + "\nrun roots [()]\n")
    for name, source in UNCHANGED:
        before = execute(args.before, source=source)
        candidate = execute(args.candidate, source=source)
        record(name, source, before, candidate, before == candidate)

    with tempfile.TemporaryDirectory() as directory:
        folder = Path(directory)
        main_file = folder / "main.yu"
        main_file.write_text("mod o;\nmod p;\nsay 1")
        (folder / "o.yu").write_text("my struct hidden {n:int}")
        p = folder / "p.yu"
        invalid = "our struct s {x:hidden}"
        p.write_text(invalid)
        before = execute(args.before, path=main_file)
        candidate = execute(args.candidate, path=main_file)
        start = invalid.find("hidden")
        record("external private", invalid, before, candidate,
               all(row["rc"] == 0 for row in before)
               and reject_at(candidate, f'p.yu:{start}..{start + 6}: Unknown("hidden")'))
        valid = "our struct s {x:hidden}\nmy struct hidden {n:int}"
        p.write_text(valid)
        before = execute(args.before, path=main_file)
        candidate = execute(args.candidate, path=main_file)
        record("external forward", valid, before, candidate,
               candidate == before and all(row["rc"] == 0 for row in candidate)
               and candidate[1]["out"] == "1\nrun roots [()]\n")

    total = len(BAD) + len(GOOD) + len(UNCHANGED) + 2
    print(f"{total - len(failures)}/{total} cases passed: {failures}")
    raise SystemExit(bool(failures))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Check written names in deferred ordinary arrow endpoints.

The diagnostic belongs to the unknown type atom, not the enclosing arrow,
and occurs before output even when the function is never called. Compare
the public types, values, output and diagnostics of the unchanged controls
against another exact binary.
"""

import argparse
import json
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[3]

BAD = [
    ("tuple input", "(missing,int)->int"),
    ("tuple output", "int->(int,missing)"),
    ("nested input arrow", "(int->missing)->int"),
    ("nested output arrow", "int->(int->missing)"),
    ("record input", "{x:missing}->int"),
    ("record output", "int->{x:missing}"),
    ("optional record output", "int->{x?:missing}"),
    ("list input", "list missing -> int"),
    ("list tuple input", "list (missing,int)->int"),
    ("grouped list input", "(list missing)->int"),
    ("list tuple output", "int->list (missing,int)"),
    ("row and tuple output", "int->[_] (missing,int)"),
]
BAD = [
    (name, f"our f(g:{arrow}):int=1\nsay 3") for name, arrow in BAD
] + [
    ("local function", "our p()={my g(f:(missing,int)->int)=1;2}\nsay 3"),
    ("local lambda", r"our p()={my g=\(f:int->(int,missing))->1;2}" + "\nsay 3"),
    ("value is not a type", "my missing=10\nour f(g:(missing,int)->int):int=1\nsay 3"),
]

CONTROL = [
    ("type variable", "our f(g:(int,'a)->'a):int=1\nsay 3"),
    ("row variable", "our f(g:int->['e] (int,'a)):int=1\nsay 3"),
    ("glob row", "our f(g:int->[_] (int,int)):int=1\nsay 3"),
    ("declared effect", "act ask:\n    our get: () -> int\nour f(g:int->[ask] (int,int)):int=1\nsay 3"),
    ("nested products", "our f(g:int->(list int,{x:int})):int=1\nsay 3"),
    ("record label", "our f(g:int->{missing:int}):int=1\nsay 3"),
    ("nested arrow", "our f(g:(int->int)->int):int=1\nsay 3"),
    ("list input", "our f(g:list (int,int)->int):int=1\nsay 3"),
    ("nominal name", "struct b {w:int}\nour f(g:(b,int)->b):int=1\nsay 3"),
    ("alias name", "type num=int\nour f(g:{x:num}->(num,int)):int=1\nsay 3"),
    ("ordinary arrow", "our f(g:int->int):int=g 2\nsay: f \\n -> n+1"),
]


def execute(binary, source):
    results = []
    for args in (["check", "--types-full", "-"], ["--print-roots", "-"]):
        proc = subprocess.run(
            [str(binary), *args],
            cwd=ROOT, input=source, capture_output=True, text=True,
            env={**os.environ, "YULANG_CACHE": "off"}, timeout=20,
        )
        results.append({"rc": proc.returncode, "out": proc.stdout, "err": proc.stderr})
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=lambda s: Path(s).resolve())
    parser.add_argument("--before", type=lambda s: Path(s).resolve(), required=True)
    args = parser.parse_args()
    failures = []
    for category, cases in (("bad", BAD), ("control", CONTROL)):
        for name, source in cases:
            before = execute(args.before, source)
            actual = execute(args.candidate, source)
            if category == "bad":
                start = source.rindex("missing")
                diagnostic = f'<stdin>.yu:{start}..{start + 7}: Unknown("missing")'
                ok = all(x["rc"] != 0 and not x["out"] and diagnostic in x["err"] for x in actual)
            else:
                ok = actual == before and all(x["rc"] == 0 for x in actual)
            print(json.dumps({"name": name, "category": category, "source": source,
                              "before": before, "candidate": actual, "ok": ok}), flush=True)
            if not ok:
                failures.append(name)
    print(f"{len(BAD) + len(CONTROL) - len(failures)}/{len(BAD) + len(CONTROL)} cases passed: {failures}")
    raise SystemExit(bool(failures))


if __name__ == "__main__":
    main()

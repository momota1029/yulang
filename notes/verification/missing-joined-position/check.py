#!/usr/bin/env python3
"""Check a written numeric projection against supplied fixed tuple alternatives.

A projection must be available on every supplied closed tuple alternative.
Compare the typed diagnostic with the numeric selector and the execution
entry point with its lowering diagnostic. For the positive and out-of-scope
controls, compare both complete outputs against the reference build.
"""

import argparse
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[3]
F = "our f b=if b: (1,) else: (1,2)\n"
BAD = [
    ("reopened", F + "our g b=(f b).1\nsay 3"),
    ("direct", "our g b=(if b: (1,) else: (1,2)).1\nsay 3"),
    ("reverse direct", "our g b=(if b: (1,2) else: (1,)).1\nsay 3"),
    ("alias", F + "our g b={my alias=f b;alias.1}\nsay 3"),
    ("identity", F + "my identity x=x\nour g b=(identity (f b)).1\nsay 3"),
    ("called short", F + "our g b=(f b).1\ng true"),
    ("called long", F + "our g b=(f b).1\ng false"),
]
CONTROL = [
    ("common position dormant", F + "our g b=(f b).0\nsay 3"),
    ("common position invoked", F + "our g b=(f b).0\ng true"),
    ("ordinary generic", "our second p=p.1\n(second (1,2),second (3,4,5))"),
    ("unrelated width", F + "our second p=p.1\n(second (1,2),second (3,4,5))"),
    ("different width list", "our f(b:bool)=if b: [(1,)] else: [(1,2)]\n(f true,f false)"),
    ("same width", "our f b=if b: (1,2) else: (3,4)\nour g b=(f b).1\n(g true,g false)"),
]


def execute(binary, source):
    result = []
    for args in (["check", "--types-full", "-"], ["--print-roots", "-"]):
        proc = subprocess.run(
            [str(binary), *args], cwd=ROOT, input=source, capture_output=True,
            text=True, timeout=30,
        )
        result.append({"rc": proc.returncode, "out": proc.stdout, "err": proc.stderr})
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=lambda s: Path(s).resolve())
    parser.add_argument("--before", required=True, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    failures = []
    for category, cases in (("bad", BAD), ("control", CONTROL)):
        for name, source in cases:
            before = execute(args.before, source)
            actual = execute(args.candidate, source)
            if category == "bad":
                start = source.index(".1")
                diagnostic = f"<stdin>.yu:{start}..{start+2}: InconsistentTypes"
                detail = ("type shape `tuple with 1 positional field` is not compatible "
                          "with required shape `tuple field .1`")
                check, run = actual
                ok = (
                    check["rc"] != 0 and not check["out"]
                    and diagnostic in check["err"] and detail in check["err"]
                    and run["rc"] != 0 and not run["out"]
                    and "compile error [yulang.lowering]" in run["err"]
                    and detail in run["err"]
                    and "run `yulang check` to see source ranges" in run["err"]
                )
            else:
                ok = actual == before
            print(json.dumps({"name": name, "source": source, "before": before,
                              "candidate": actual, "ok": ok}), flush=True)
            if not ok:
                failures.append(name)
    print(f"{len(BAD)+len(CONTROL)-len(failures)}/{len(BAD)+len(CONTROL)} cases passed: {failures}")
    raise SystemExit(bool(failures))


if __name__ == "__main__":
    main()

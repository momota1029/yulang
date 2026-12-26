#!/usr/bin/env python3
"""Check ordinary list alternatives at the native CLI boundary.

A failed length or item test must not supply a rest or item binding.
If no alternative succeeds, the fallback arm executes without reading
those bindings. A successful choice still commits before its guard.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[3]
GOOD = (
    ("plain empty", "pub f(xs:list int)=case xs: [x,..rs] | [..rs,x]->rs,_->[]\nsay: f []", "f: list int -> list int", "[]", 1),
    ("guarded empty", "pub f(xs:list int)=case xs: [x,..rs] | [..rs,x] if {say rs;false}->9,_->7\nsay: f []", "f: list int -> [out] int", "7", 1),
    ("repeated calls", "pub f(xs:list int)=case xs: [x,..rs] | [..rs,x] if {say rs;false}->9,_->7\nsay: f [3,4,5]\nsay: f []", "f: list int -> [out] int", "[4, 5]\n7\n7", 2),
    ("different widths", "pub f(xs:list int)=case xs: [0,x,..rs] | [x,..rs] if {say rs;true}->x,_->99\nsay: f [0,3,4]\nsay: f [1,2,3]\nsay: f []", "f: list int -> [out] int", "[4]\n3\n[2, 3]\n1\n99", 3),
    ("three alternatives", "pub f(xs:list int)=case xs: [0,x,..rs] | [1,x,..rs] | [x,..rs,2]->(x,rs),_->(9,[])\nsay: f [0,3,4]\nsay: f [1,3,4]\nsay: f [3,4,2]\nsay: f [3,4,5]\nsay: f []", "f: list int -> (int, list int)", "(3, [4])\n(3, [4])\n(3, [4])\n(9, [])\n(9, [])", 5),
    ("three different widths", "pub f(xs:list int)=case xs: [0,0,x,..rs] | [1,x,..rs] | [x,..rs]->(x,rs),_->(9,[])\nsay: f [0,0,3,4]\nsay: f [1,3,4]\nsay: f [3,4]\nsay: f []", "f: list int -> (int, list int)", "(3, [4])\n(3, [4])\n(3, [4])\n(9, [])", 4),
    ("item tests miss", "pub f(xs:list int)=case xs: [1,..rs] | [..rs,2]->rs,_->[]\nsay: f [1,3]\nsay: f [3,2]\nsay: f [3,4]\nsay: f []", "f: list int -> list int", "[3]\n[3]\n[]\n[]", 4),
)
BAD = (
    ("different binding interface", "pub f(xs:list int)=case xs: [x,..rs] | [..other,x]->x,_->0\nsay 3", "AlternativeBindings"),
    ("missing length coverage", "pub f(xs:list int)=case xs: [x,..rs] | [..rs,x]->rs\nsay 3", "NonExhaustiveCase"),
    ("guard does not cover", "pub f(xs:list int)=case xs: []->0,[x,..rs] | [..rs,x] if true->x\nsay 3", "NonExhaustiveCase"),
)
UNCHANGED = (
    ("plain trim", "pub f(xs:list int)=case xs: [x,..rs,y]->rs,_->[]\nsay: f [3,4,5]\nsay: f []"),
    ("successful first choice guard once", "pub f(xs:list int)=case xs: [x,..rs] | [..rs,x] if {say rs;false}->9,_->7\nsay: f [3,4,5]"),
    ("scalar alternatives", "pub f(xs:list int)=case xs: [x,_] | [_,x] if {say x;x==2}->x,_->0\nsay: f [1,2]\nsay: f [2,1]\nsay: f []"),
    ("different widths without rest", "pub f(xs:list int)=case xs: [x] | [_,x]->x,_->9\nsay: f [7]\nsay: f [0,8]\nsay: f []"),
    ("whole original alias", "pub f(xs:list int)=case xs: ([_,..] as whole)|whole->whole\nsay: f []\nsay: f [3,4]"),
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

    def record(name, source, before, candidate, ok):
        print(json.dumps({"name": name, "source": source, "before": before,
                          "candidate": candidate, "ok": ok}), flush=True)
        if not ok:
            failures.append(name)

    for name, source, signature, output, roots in GOOD:
        before = execute(args.before, source)
        candidate = execute(args.candidate, source)
        ok = before[0] == candidate[0] == {"rc": 0, "out": signature + "\n", "err": ""}
        ok &= before[1]["rc"] != 0 and before[1]["err"] == "invalid code image\n"
        ok &= candidate[1] == {
            "rc": 0, "out": output + "\nrun roots [" + ", ".join(["()"] * roots) + "]\n", "err": "",
        }
        record(name, source, before, candidate, bool(ok))
    for name, source, cause in BAD:
        before = execute(args.before, source)
        candidate = execute(args.candidate, source)
        ok = before == candidate and all(
            row["rc"] != 0 and not row["out"] and cause in row["err"] for row in candidate
        )
        record(name, source, before, candidate, ok)
    for name, source in UNCHANGED:
        before = execute(args.before, source)
        candidate = execute(args.candidate, source)
        record(name, source, before, candidate, before == candidate and all(row["rc"] == 0 for row in candidate))
    total = len(GOOD) + len(BAD) + len(UNCHANGED)
    print(f"{total - len(failures)}/{total} cases passed: {failures}")
    raise SystemExit(bool(failures))


if __name__ == "__main__":
    main()

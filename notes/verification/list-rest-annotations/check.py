#!/usr/bin/env python3
"""Exercise invariant ordinary list rest binders using native check and run.

Only direct named rest binders with a scalar list type belong to these
positive cases. Other annotated patterns are not enabled by this check.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[3]
GOOD = (
    ("whole rest", "pub f(xs:list int)=case xs: [..rs:list int]->rs\nsay: f [3,4,5]", "[3, 4, 5]", "f: list int -> list int"),
    ("empty rest", "pub f(xs:list int)=case xs: [..rs:list int]->rs\nsay: f []", "[]", "f: list int -> list int"),
    ("grouped rest", "pub f(xs:list int)=case xs: [..(rs:list int)]->rs\nsay: f [3,4,5]", "[3, 4, 5]", "f: list int -> list int"),
    ("uncalled constraint", "pub f(xs:list int)=case xs: [..rs:list int]->rs\nsay 3", "3", "f: list int -> list int"),
    ("middle", "pub f(xs:list int)=case xs: [x,..rs:list int,y]->(x,rs,y),_->(0,[],0)\nsay: f [3,4,5]", "(3, [4], 5)", "f: list int -> (int, list int, int)"),
    ("short", "pub f(xs:list int)=case xs: [x,..rs:list int,y]->(x,rs,y),_->(0,[],0)\nsay: f [3]", "(0, [], 0)", "f: list int -> (int, list int, int)"),
    ("alias", "pub f(xs:list int)=case xs: ([x,..rs:list int] as all)->(x,rs,all),_->(0,[],[])\nsay: f [3,4,5]", "(3, [4, 5], [3, 4, 5])", "f: list int -> (int, list int, list int)"),
    ("ordered guard", "pub f(xs:list int)=case xs: [x,..rs:list int] | [..rs:list int,x] if {say rs;false}->9,_->7\nsay: f [3,4,5]", "[4, 5]\n7", "f: list int -> [out] int"),
    ("guard skipped", "pub f(xs:list int)=case xs: [x,..rs:list int] if {say rs;false}->9,_->7\nsay: f []", "7", "f: list int -> [out] int"),
    ("all typed alternatives miss", "pub f(xs:list int)=case xs: [x,..rs:list int] | [..rs:list int,x] if {say rs;false}->9,_->7\nsay: f []", "7", "f: list int -> [out] int"),
    ("float list", "pub f(xs:list float)=case xs: [..rs:list float]->rs\nsay: f [3.0,4.0]", "[3.0, 4.0]", "f: list float -> list float"),
    ("str list", 'pub f(xs:list str)=case xs: [..rs:list str]->rs\nsay: f ["a","b"]', '[a, b]', "f: list str -> list str"),
    ("direct typed", "my xs:list int=[1,2]\nsay: case xs: [..rs:list int]->rs", "[1, 2]", None),
    ("qualified standard", "pub f(xs:list int)=case xs: [..rs:std::data::list::list int]->rs\nsay: f [3,4]", "[3, 4]", "f: list int -> list int"),
    ("qualified middle", "pub f(xs:list int)=case xs: [x,..rs:std::data::list::list int,y]->rs,_->[]\nsay: f [3,4,5]", "[4]", "f: list int -> list int"),
    ("fresh literal center", "say: case [1,2]: [..rs:list float]->rs", "[1.0, 2.0]", None),
)
BAD = (
    ("invariant dormant", "pub f(xs:list int)=case xs: [..rs:list float]->rs\nsay 3", "InconsistentTypes"),
    ("invariant empty", "pub f(xs:list int)=case xs: [..rs:list float]->rs\nsay: f []", "InconsistentTypes"),
    ("invariant str after catch-all", "pub f(xs:list int)=case xs: _->0,[x,..rs:list str]->1\nsay 3", "InconsistentTypes"),
    ("duplicate", "pub f(xs:list int)=case xs: [rs,..rs:list int]->0,_->1\nsay 3", 'Duplicate("rs")'),
    ("different alternative names", "pub f(xs:list int)=case xs: [x,..rs:list int] | [..other:list int,x]->x,_->0\nsay 3", "AlternativeBindings"),
    ("guard does not cover", "pub f(xs:list int)=case xs: [..rs:list int] if true->rs\nsay 3", "NonExhaustiveCase"),
    ("width does not cover", "pub f(xs:list int)=case xs: [x,..rs:list int]->rs\nsay 3", "NonExhaustiveCase"),
    ("too-short invalid annotation", "my xs:list int=[3]\nsay: case xs: [x,..rs:list float,y]->0,_->1", "InconsistentTypes"),
    ("too-short invalid body", 'my xs:list int=[3]\nsay: case xs: [x,..rs:list int,y]->x+"z",_->1', "InconsistentTypes"),
    ("typed empty literal", "my xs:list int=[]\nsay: case xs: [..rs:list float]->rs", "InconsistentTypes"),
    ("enum shadow", "enum list 'a = item 'a\npub f()=case [1,2]: [..rs:list int]->rs\nsay 3", "Unsupported"),
    ("structure shadow", "struct list 'a {value:'a}\npub f()=case [1,2]: [..rs:list int]->rs\nsay 3", "Unsupported"),
    ("alias shadow", "type list=int\npub f()=case [1,2]: [..rs:list int]->rs\nsay 3", "Unsupported"),
    ("qualified shadow", "mod std:\n    pub mod data:\n        pub mod list:\n            pub struct list 'a {value:'a}\npub f()=case [1,2]: [..rs:std::data::list::list int]->rs\nsay 3", "Unsupported"),
    ("non-scalar rest", "pub f(xs:list int)=case xs: [..rs:list (int,int)]->rs\nsay: f [3,4]", "Unsupported"),
)
UNCHANGED = (
    ("plain int trim", "pub f(xs:list int)=case xs: [x,..rs,y]->rs,_->[]\nsay: f [3,4,5]"),
    ("plain float trim", "pub f(xs:list float)=case xs: [x,..rs,y]->rs,_->[]\nsay: f [3.0,4.0,5.0]"),
    ("plain empty trim", "pub f(xs:list int)=case xs: [x,..rs,y]->rs,_->[]\nsay: f [3,5]"),
    ("plain separate aliases", "pub f(xs:list int)=case xs: ([x,..rs] as all)->(rs,all),_->([],[])\nsay: f [3,4,5]"),
    ("all plain alternatives miss", "pub f(xs:list int)=case xs: [x,..rs] | [..rs,x]->rs,_->[]\nsay: f []"),
    ("plain alternatives repeat", "pub f(xs:list int)=case xs: [x,..rs] | [..rs,x] if {say rs;false}->9,_->7\nsay: f [3,4,5]\nsay: f []"),
)
UNSUPPORTED = (
    ("typed front remains unsupported", "our f(n:int)=case [n,2]: [(x:float),.._] -> x, _ -> 0.0\nsay:f 41"),
    ("typed root binder remains unsupported", "pub f(xs:list int)=case xs: rs:list int->rs\nsay: f [3,4]"),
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

    for name, source, output, signature in GOOD:
        before = execute(args.before, source)
        candidate = execute(args.candidate, source)
        ok = all(row["rc"] == 0 and not row["err"] for row in candidate)
        ok &= candidate[0]["out"].splitlines() == ([signature] if signature else [])
        ok &= candidate[1]["out"] == output + "\nrun roots [()]\n"
        record(name, source, before, candidate, bool(ok))
    for name, source, cause in BAD:
        before = execute(args.before, source)
        candidate = execute(args.candidate, source)
        ok = all(row["rc"] != 0 and not row["out"] and cause in row["err"] for row in candidate)
        record(name, source, before, candidate, ok)
    for name, source in UNCHANGED:
        before = execute(args.before, source)
        candidate = execute(args.candidate, source)
        record(name, source, before, candidate, before == candidate and all(row["rc"] == 0 for row in candidate))
    for name, source in UNSUPPORTED:
        before = execute(args.before, source)
        candidate = execute(args.candidate, source)
        record(name, source, before, candidate, before == candidate and all(row["rc"] != 0 and not row["out"] for row in candidate))
    total = len(GOOD) + len(BAD) + len(UNCHANGED) + len(UNSUPPORTED)
    print(f"{total - len(failures)}/{total} cases passed: {failures}")
    raise SystemExit(bool(failures))


if __name__ == "__main__":
    main()

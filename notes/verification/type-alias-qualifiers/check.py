#!/usr/bin/env python3
"""Compare value namespace resolution for short names also used as type aliases.

A declaration of a transparent alias does not introduce a constructor
namespace. Independently declared modules, roles and the prelude must
still resolve as before. Called and dormant bodies must agree on the
name diagnostic in each function. The direct expression retains its
original diagnostic and range.
"""

import argparse
import json
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[3]
PREFIX = "enum e:\n    c\ntype te=e\n"
BAD = tuple(
    (name + " " + mode, header + "\n" + tail, mode == "dormant")
    for name, header in (
        ("bare", PREFIX + "our f()=te::c"),
        ("annotated", PREFIX + "our f():e=te::c"),
        ("applied", "enum e:\n    c int\ntype te=e\nour f()=te::c 3"),
        ("scalar", "type te=int\nour f()=te::c"),
        ("grouped", PREFIX + "our f()=(te::c)"),
        ("utf8", "// 日本語 🦋\n" + PREFIX + "our f()=te::c"),
    )
    for mode, tail in (("dormant", "say 1"), ("called", "say: f()"))
)
GOOD = (
    ("annotation", PREFIX + "our f(x:te):int=case x: e::c -> 7",
     "say: f e::c", "7"),
    ("module", PREFIX + "mod te:\n    our c()=7\nour f()=te::c()",
     "say: f()", "7"),
    ("role", "type D=int\nrole D 'a:\n    our d: () -> 'a\n"
     "impl D int:\n    our d ()=7\nour f():int=D::d()",
     "say: f()", "7"),
    ("effect companion", "type te=int\nact e:\n    our get: () -> int\n    our seven()=7\n"
     "mod child:\n    enum e:\n        c\n    our f()=e::seven()",
     "say: child::f()", "7"),
    ("error helper", "error bad:\n    x\nmod child:\n    type bad=int\n"
     "    our f()=bad::wrap: 7",
     "say: case child::f():\n    result::ok n -> n\n    result::err _ -> 0", "7"),
    ("built-in result", "type result=int\nour f()=result::ok 7",
     "say: f()", "ok 7"),
    ("host", "type net=int\nour f()=net::listen 42",
     "my x=std::io::net::net_err::wrap:\n"
     "    catch f():\n        std::io::net::net::listen port, k -> k (result::err net_err::closed)\n"
     "        v -> v\nsay: case x:\n    result::err net_err::closed -> 33\n    _ -> 0",
     "33"),
)

UNCHANGED_REJECTION = (
    ("direct", PREFIX + "say te::c"),
    ("linked alias", "mod o:\n    enum e:\n        c\n    type te=e\n    our f()=te::c\nsay 1"),
    ("effect alias collision", "act e:\n    our get: () -> int\n    our seven()=7\n"
     "mod child:\n    type e=int\n    our f()=e::seven()\nsay: child::f()"),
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

    for name, source, was_accepted in BAD:
        start = len(source[:source.rfind("te::c")].encode())
        diagnostic = f'<stdin>.yu:{start}..{start + 2}: Unknown("te")'
        before = execute(args.before, source)
        candidate = execute(args.candidate, source)
        record(name, source, before, candidate,
               all((row["rc"] == 0) == was_accepted for row in before)
               and all(row["rc"] != 0 and not row["out"] and diagnostic in row["err"]
                       for row in candidate))
    for name, header, called, expected in GOOD:
        for mode, tail, expected in (("called", called, expected), ("dormant", "say 1", "1")):
            source = header + "\n" + tail
            before = execute(args.before, source)
            candidate = execute(args.candidate, source)
            record(name + " " + mode, source, before, candidate,
                   candidate == before and all(row["rc"] == 0 for row in candidate)
                   and candidate[1]["out"] == expected + "\nrun roots [()]\n")
    for name, source in UNCHANGED_REJECTION:
        before = execute(args.before, source)
        candidate = execute(args.candidate, source)
        record(name, source, before, candidate,
               candidate == before and all(row["rc"] != 0 and not row["out"] for row in before))
    total = len(BAD) + 2 * len(GOOD) + len(UNCHANGED_REJECTION)
    print(f"{total - len(failures)}/{total} cases passed: {failures}")
    raise SystemExit(bool(failures))


if __name__ == "__main__":
    main()

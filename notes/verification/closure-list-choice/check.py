#!/usr/bin/env python3
"""Exercise ordinary heterogeneous joins that carry a whole closure list.

Run with the candidate release executable, optionally with --before pointing
to the earlier release. The earlier release rejects the corrected uses of
a structural function list, but already infers the correct union when it
does not execute the function. No general mixed-list support is expected.
"""
import argparse
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[3]
FIXTURE = ROOT / "crates/yu-core/tests/fixtures/closure-list-choice.yu"
PRELUDE = r"our f(b:bool) = if b: [\(x:int) -> x+1] else: 1"
UNION = "bool -> (int | array (int -> int))"
IDENTITY = "my identity x = x\n"
NAMED = "my inc(n:int) = n+1\n"
PARTIAL = "my plus(n:int,m:int) = n+m\n"
CORRECTED = [
    ("left list", PRELUDE + "\n(f true,f false)",
     f"f: {UNION}\n", "run roots [([<closure>], 1)]\n"),
    ("right list", r"our f(b:bool) = if b: 1 else: [\(x:int) -> x+1]"
     + "\n(f true,f false)",
     f"f: {UNION}\n", "run roots [(1, [<closure>])]\n"),
    ("captured list", r"our f(n:int,b:bool) = if b: [\(x:int) -> x+n] else: 1"
     + "\n(f(1,true),f(2,false))",
     f"f: int -> {UNION}\n", "run roots [([<closure>], 1)]\n"),
    ("ordinary identity transports the closure-list choice",
     IDENTITY + PRELUDE + "\n(identity (f true),identity (f false))",
     f"f: {UNION}\n", "run roots [([<closure>], 1)]\n"),
    ("named function list", NAMED + "our f(b:bool) = if b: [inc] else: 1"
     + "\n(f true,f false)",
     f"f: {UNION}\n", "run roots [([<closure>], 1)]\n"),
    ("partial function list", PARTIAL + "our f(b:bool) = if b: [plus 1] else: 1"
     + "\n(f true,f false)",
     f"f: {UNION}\n", "run roots [([<closure>], 1)]\n"),
    ("both branch orders, capture and effects", FIXTURE.read_text(),
     f"pick: {UNION}\nreverse: {UNION}\ncaptured: int -> {UNION}\n",
     "41\n0\nrun roots [([<closure>], 1, 1, [<closure>], [<closure>], 1, [<closure>], 1)]\n"),
]
CONTROLS = [
    ("unused union already has a type", PRELUDE + "\nsay 3",
     f"f: {UNION}\n", "3\nrun roots [()]\n"),
    ("plain function list", r"our f b = [\(x:int) -> x+1]" + "\nf true",
     "f: any -> array (int -> int)\n", "run roots [[<closure>]]\n"),
    ("plain named function list", NAMED + "our f b = [inc]\nf true",
     "f: any -> array (int -> int)\n", "run roots [[<closure>]]\n"),
    ("plain partial function list", PARTIAL + "our f b = [plus 1]\nf true",
     "f: any -> array (int -> int)\n", "run roots [[<closure>]]\n"),
    ("ordinary identity transports an existing choice",
     IDENTITY + "our f(b:bool) = if b: [1,2] else: 1"
     + "\n(identity (f true),identity (f false))",
     "f: bool -> (int | array int)\n", "run roots [([1, 2], 1)]\n"),
    ("fixture definitions already have types", FIXTURE.read_text().rsplit("\n", 2)[0] + "\nsay 3",
     f"pick: {UNION}\nreverse: {UNION}\ncaptured: int -> {UNION}\n",
     "3\nrun roots [()]\n"),
    ("plain scalar list choice", "our f b = if b: [1,2] else: 1\n(f true,f false)",
     "f: bool -> (int | array int)\n", "run roots [([1, 2], 1)]\n"),
    ("plain enum list choice", "our f b = if b: [opt::just 1] else: 1\n(f true,f false)",
     "f: bool -> (int | array (opt int))\n", "run roots [([opt::just 1], 1)]\n"),
]
REFUSED = [
    ("mixed element in an invariant list", "my xs:list int = [f true]"),
    ("comparison", "f true == f false"),
    ("case", "case f true:\n    x -> x"),
    ("mutable assignment", "my g b = {my $x = f b; $x}\ng true"),
]


def execute(binary, source):
    results = []
    for args in [["check", "--types-full", "-"], ["--print-roots", "-"]]:
        proc = subprocess.run([str(binary), *args], cwd=ROOT, input=source,
                              capture_output=True, text=True, timeout=30)
        results.append({"rc": proc.returncode, "out": proc.stdout, "err": proc.stderr})
    return results


def successful(results, types, roots):
    return results == [{"rc": 0, "out": types, "err": ""},
                       {"rc": 0, "out": roots, "err": ""}]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=lambda s: Path(s).resolve())
    parser.add_argument("--before", type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    for cases, corrected in [(CORRECTED, True), (CONTROLS, False)]:
        for name, source, types, roots in cases:
            candidate = execute(args.candidate, source)
            before = execute(args.before, source) if args.before else None
            print(json.dumps({"name": name, "source": source,
                              "before": before, "candidate": candidate}), flush=True)
            assert successful(candidate, types, roots), (name, candidate)
            if before is not None:
                if corrected:
                    assert all(x["rc"] != 0 and "Unsupported(IfExpression)" in x["err"]
                               for x in before), (name, before)
                else:
                    assert candidate == before, (name, before)
    for name, body in REFUSED:
        source = PRELUDE + "\n" + body
        candidate = execute(args.candidate, source)
        before = execute(args.before, source) if args.before else None
        print(json.dumps({"name": name, "source": source,
                          "before": before, "candidate": candidate}), flush=True)
        assert all(x["rc"] != 0 and not x["out"] for x in candidate), (name, candidate)
        if before is not None:
            assert all(x["rc"] != 0 and not x["out"] for x in before), (name, before)
    print(f"{len(CORRECTED) + len(CONTROLS) + len(REFUSED)} cases passed.")


if __name__ == "__main__":
    main()

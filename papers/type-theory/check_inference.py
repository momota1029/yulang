"""Check the current examples for the inference essay. Add --koka to run the Koka 3.2.9 cases."""

import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from check import check, rejected, source


def yulang_examples():
    twice = "twice: (('a | 'b) ['e] -> ['e] 'b) -> 'a -> ['e] 'b"
    check(source("twice.yu"), twice, "zero: any -> int", "direct: () -> int",
          "same: () -> int", "mixed: () -> int", output="0\n0\n0\n")
    width = (source("twice.yu").splitlines()[0] +
             '\npub width(s: str) = s.len\npub bad() = twice width "seed"\n')
    rejected(width, "InconsistentTypes")
    step = source("step.yu")
    check(step, twice,
          "next: {n: 'a} -> [out] {n: ('a | int)} where ('a | int): Add, 'a: Display",
          "demo: () -> [out] {n: int}", output="3\n4\n5\n")
    rejected(step + "\npub lost() = demo().label\n", "InconsistentTypes")
    check(source("routing.yu"),
          "compose: ('a ['e] -> ['d] 'b) -> ('c -> ['e] 'a) -> 'c -> ['d, 'e?] 'b",
          "exposed: ('a ['e] -> ['d] 'b) -> ('c -> ['e[ask]] 'a) -> 'c -> ['d, 'e?] 'b",
          "take: 'a [ask, 'r] -> ['r] ('a | int)", "query: () -> [ask] int",
          "shielded: () -> [ask] int", "handled: () -> int", output="9\n0\n")
    signature = ": (() -> ['e[box]] 'a) -> ['e] ('a | int)"
    siblings = source("siblings.yu")
    box_types = ("on_get" + signature, "on_peek" + signature, "read: () -> [box] int",
                 "hit: () -> [box] int", "miss: () -> [box] int")
    check(siblings, *box_types, output="1\n1\n")
    # Only miss sends get to the outer handler.
    check(siblings.replace("outer 1", "outer 9"), *box_types, output="1\n9\n")
    state = source("sharing.yu")
    check(state, "work: 'a -> [state('a | 'b & int)] int",
          "ignore_write: any -> int", "read_back: int -> int", output="1\n42\n")
    rejected(state.replace("read_back 42", 'read_back "ok"'), "str is not int")
    partial = source("partial.yu")
    check(partial, "keep: any -> 'a -> 'a", "two: () -> (int, str)", output="(42, seed)\n")
    rejected(partial.replace("keep 1", "keep (0+1)"), "int is not str")
    skip = source("skip.yu")
    check(skip, twice, twice.replace("twice:", "thrice:"),
          "optional: bool -> (('a | 'b) ['e] -> ['e] 'b) -> 'a -> ['e] ('a | 'b)",
          "run_three: () -> int", "run_some: bool -> int | str", output="0\n0\nseed\n")
    rejected(skip + "\npub bad(): int = run_some true\n", "int | str is not int")
    check(skip.replace("else: x", "else: f x"),
          "optional: bool -> (('a | 'b) ['e] -> ['e] 'b) -> 'a -> ['e] 'b",
          "run_some: bool -> int", output="0\n0\n0\n")
    print("Yulang passed (seven programs, two variations and five negative cases).")


def koka_examples(directory):
    koka = shutil.which(os.environ.get("KOKA", "koka"))
    if not koka:
        raise SystemExit("Set KOKA to the path of the Koka 3.2.9 compiler.")
    binary = Path(koka).absolute()

    def compile_case(name, program, flag="-e"):
        path = directory / (name + ".kk")
        path.write_text(program, encoding="utf-8")
        return subprocess.run(
            [binary, "-v0", "--console=raw", "--showtypesigs", "--builddir=build",
             flag, path.name], cwd=directory, text=True, capture_output=True,
            encoding="utf-8", timeout=180,
        )

    def verify(name, output, signatures):
        run = compile_case(name, source(name + ".kk"))
        lines = run.stdout.splitlines()
        types = dict(re.findall(r"^" + name + r"/(\S+?)\s*:\s*(.+)$", run.stdout, re.M))
        if (run.returncode or lines[:len(output)] != output or
                not signatures.items() <= types.items()):
            raise AssertionError(run)

    verify("twicecase", ["0", "0", "0"], {
        "twice": "forall<a,e> (f : (a) -> e a, x : a) -> e a",
        "zero": "forall<a> (x : a) -> int",
        "direct": "() -> int", "same": "() -> int", "mixed": "() -> int",
        "poly": "forall<a> (f : forall<b> (b) -> int, x : a) -> int",
    })

    def mismatch(program):
        run = compile_case("rejected", program, "-l")
        if not run.returncode or not all(s in run.stdout + run.stderr for s in
                                         ("types do not match", "inferred type: string",
                                          "expected type: int")):
            raise AssertionError(run)

    mismatch(source("twicecase.kk").replace('poly(zero,"seed")', 'twice(zero,"seed")'))
    verify("storagecase", ["1", "42"], {
        "work": "(x : int) -> (storage<int>) int",
        "ignore-write": "(x : int) -> int", "read-back": "(x : int) -> int",
    })
    mismatch(source("storagecase.kk").replace("ignore-write(42)", 'ignore-write("ok")'))
    verify("splitcase", ["1", "42"], {
        "work": "forall<a> (x : a) -> (storage<a,int>) int",
        "ignore-write": "forall<a> (x : a) -> int", "read-back": "(x : int) -> int",
    })
    mismatch(source("splitcase.kk").replace("read-back(42)", 'read-back("ok")'))
    verify("route", ["9", "0"], {
        "compose": "forall<a,b,c,e> (f : (a) -> e b, g : (c) -> e a, x : c) -> e b",
        "delayed": "forall<a,b,c,e,e1> (f : (() -> e a) -> e1 b, g : (c) -> e a, x : c) -> e1 b",
        "take": "forall<e> (action : () -> <ask|e> int) -> e int",
        "shielded": "() -> ask int", "local": "() -> int",
    })
    print("Koka passed (four programs and three negative cases).")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--koka", action="store_true")
    args = parser.parse_args()
    yulang_examples()
    if args.koka:
        with tempfile.TemporaryDirectory(prefix="yu-inference-") as tmp:
            koka_examples(Path(tmp))
    else:
        print("Koka not requested. Use --koka for the full comparison.")

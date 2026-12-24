"""Check §6.2 collection equality and §4.7 sharing from the repository root."""

import argparse
import itertools
import subprocess
from pathlib import Path


def check(cli, source, expected):
    for flags in ([], ["--print-roots"]):
        run = subprocess.run(
            [cli, "run", *flags], input=source, capture_output=True, encoding="utf-8", timeout=30
        )
        if expected is None:
            ok = run.returncode == 1 and not run.stdout and "Branch(Inconsistent)" in run.stderr
        else:
            lines = run.stdout.splitlines()
            if flags and lines and lines[-1].startswith("run roots ["):
                lines.pop()
            ok = run.returncode == 0 and not run.stderr and lines == expected
        if not ok:
            raise AssertionError((flags, source, expected, run.returncode, run.stdout, run.stderr))


def matrices():
    # Each row lists distinct values unless an explicit partition is supplied.
    # None denotes a value that is unequal even to itself.
    yield "nested", "list (opt (list int))", "", [
        "[]", "[nil]", "[just []]", "[just [1]]", "[just [1],nil]", "[nil,just [1]]",
        "[just [],just [1]]", "[just [1],just []]", "[just [1,2]]", "[just [1],just [2]]",
    ], None
    yield "text", "list (opt str)", "", [
        "[]", "[nil]", '[just ""]', '[just "abc"]', '[just "α",nil]', '[nil,just "α"]', "[nil,nil]",
    ], None
    yield "bool", "opt (list bool)", "", [
        "nil", "just []", "just [true]", "just [false]", "just [false,true]", "just [true,false]",
    ], None
    yield "option", "opt (opt str)", "", [
        "nil", "just nil", 'just (just "x")', 'just (just "")',
    ], None
    yield "float", "list (opt float)", "my nan = 0.0/0.0\n", [
        "[]", "[nil]", "[just (-0.0)]", "[just 0.0]", "[just nan]", "[just (2.0/4.0)]",
        "[just 0.5]", "[just nan,nil]",
    ], [0, 1, 2, 2, None, 3, 3, None]
    prelude = """struct leaf {key:int, other:int}
impl Eq leaf:
    our x.eq y = x.key == y.key
my a = leaf {key:1,other:2}
my b = leaf {key:1,other:3}
my c = leaf {key:2,other:3}
"""
    yield "custom", "list (opt leaf)", prelude, [
        "[]", "[nil]", "[just a]", "[just b]", "[just c]", "[just a,just b]", "[just b,just a]",
        "[just b,nil]", "[nil,just b]",
    ], [0, 1, 2, 2, 3, 4, 4, 5, 6]


def comparisons(cli, emit):
    count = 0
    for name, ty, header, rows, groups in matrices():
        if groups is None:
            groups = range(len(rows))
        bindings = "".join(f"my a{i}:{ty} = {row}\n" for i, row in enumerate(rows))
        pairs = list(itertools.product(range(len(rows)), repeat=2))
        expected = [
            "true" if groups[i] is not None and groups[i] == groups[j] else "false"
            for i, j in pairs
        ]
        for label, op in [("operator", " == "), ("method", ".eq ")]:
            calls = "".join(f"say: a{i}{op}a{j}\n" for i, j in pairs)
            source = header + bindings + calls
            check(cli, source, expected)
            if emit:
                (emit / f"{name}-{label}.yu").write_text(source, encoding="utf-8")
        count += len(pairs)
    return count


def fold_cases():
    yield "convert", r"""my read_value = std::text::str::to_int
my text = ["","1","2"]
my xs = text.fold []: \acc s -> acc+[s.to_int]
my ys = text.map read_value
case xs:
    [nil,just a,just b] -> say: (a,b,xs == ys,xs.eq [nil,just 1,just 2])
    _ -> say false
my z = text.fold nil: \acc s -> s.to_int
say: (z,z == just 2,z.eq nil)
""", ["(1, 2, true, true)", "(just 2, true, false)"]
    yield "missing", r"""my xs = ["q",""].fold []: \acc s -> acc+[s.to_int]
my ys = ["","q"].map: \s -> s.to_int
say: (xs == ys,xs.eq [nil,nil],xs == [just 1,nil])
my none = ["q",""].fold nil: \acc s -> s.to_int
say: (none == nil,none.eq (just 1))
""", ["(true, true, false)", "(true, false)"]
    yield "nested", r"""my xs = [[1,2],[],[3]].fold []: \acc x -> acc+[just x]
say: (xs == [just [1,2],just [],just [3]],xs.eq [just [1,2],nil,just [3]])
case xs:
    [just [a,b],just [],just [c]] -> say (a,b,c)
    _ -> say false
""", ["(true, false)", "(1, 2, 3)"]
    # Detect reversed operands and shortcuts based on shared storage.
    yield "ordered", r"""struct leaf {key:int}
impl Eq leaf:
    our x.eq y = x.key == 1 and y.key == 2
my a = leaf {key:1}
my b = leaf {key:2}
my xs = [a,a].fold []: \acc x -> acc+[just x]
my ys = [just b,just b]
say: (xs == xs,xs == ys,ys.eq xs,ys.eq ys)
say: (just xs == just ys, [ys] == [xs])
""", ["(false, true, false, false)", "(true, false)"]


def sharing(cli):
    valid = invalid = 0
    for seed in ("[nil]", "[nil]+[nil]", "[]+[]", "[]"):
        first = "[just [1]]" if "nil" in seed else "[[1]]"
        for item in ("2", "(just 2)", "[true]", '["x"]', "[1]", "[1.0]"):
            second = f"[just {item}]" if "nil" in seed else f"[{item}]"
            compatible = seed == "[]" or item in ("[1]", "[1.0]")
            for uses in (
                f"say: (x == {first},x == {second})",
                f"say: x == {first}\nsay: x == {second}",
                f"say: x == {second}\nsay: x == {first}",
                f"my y=x\nsay: x == {first}\nsay: y == {second}",
            ):
                expected = ["(false, false)"] if "\n" not in uses else ["false", "false"]
                check(cli, f"my x = {seed}\n{uses}\n", expected if compatible else None)
                if compatible:
                    valid += 1
                else:
                    invalid += 1
    return valid, invalid


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli")
    parser.add_argument("--emit", type=Path, help="new directory for Playground inputs")
    args = parser.parse_args()
    if args.emit:
        args.emit.mkdir()
    pairs = comparisons(args.cli, args.emit)
    for name, source, expected in fold_cases():
        check(args.cli, source, expected)
        if args.emit:
            (args.emit / f"fold-{name}.yu").write_text(source, encoding="utf-8")
    valid, invalid = sharing(args.cli)
    print(f"{pairs} ordered pairs per spelling, {valid} valid and {invalid} invalid sharing cases")

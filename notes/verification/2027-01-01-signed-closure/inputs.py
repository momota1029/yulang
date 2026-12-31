"""Exercise choice inputs before and after an independent element or row check."""
from itertools import product
from pathlib import Path
import sys


def samples():
    bodies = (
        r"xs.map: \x -> (x,d)",
        r"xs.map: \x -> x+d",
        "(xs[0],d)",
        "(xs[0]+2,d+1)",
        r"(0..<4).map: \x -> (d,x)",
        "(xs,d)",
        "\n    say: d\n    xs[0]",
        "\n    for x in xs:\n        say: x\n    d",
        "\n    my z = (d,xs[0])\n    z",
        "d == xs[0]",
        r"d.map: \x -> (xs,x)",
        "if xs[0]: d else: xs[1]",
    )
    for expr, default, supplied, arg in product(
        bodies, ("1", "1.5", "true", '"s"', "[1,2]", "(0..<3)"),
        (None, "3", "false", "[2,3]"), ("[1,2]", "[true,false]"),
    ):
        call = f"f({arg})" if supplied is None else f"f {{d:{supplied},}} {arg}"
        yield f"our f {{d = {default}}} xs = {expr}\nsay: {call}\n"


def families(n):
    yield "iterate", "".join(
        f"our f{i} {{d={i}}} xs = xs.map: \\v -> (v,d)\n" for i in range(n))
    yield "rows", "".join(
        f"our f{i} {{d={i}}} xs =\n    for x in xs:\n        say: x\n    d\n" for i in range(n))
    yield "depend", "".join(
        f"our f{i} {{d={i}}} xs = xs.map: \\v -> v+d\n" for i in range(n))
    yield "dense", "our f x = (" + ",".join(f"x+{i}" for i in range(n)) + ")\n"
    yield "sparse", ("our keep x = x\nour as_int (x:int) = x\nour f x = (" +
                     ",".join("as_int (keep x)" for _ in range(n)) + ")\n")


if __name__ == "__main__":
    root = Path(sys.argv[1])
    for d in ("cross", "width"):
        (root / d).mkdir()
    for i, s in enumerate(samples()):
        (root / f"cross/c{i:04}.yu").write_text(s)
    for n in (8, 32, 128, 512):
        for name, s in families(n):
            (root / f"width/{name}{n:03}.yu").write_text(s)

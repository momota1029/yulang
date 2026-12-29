"""Bounded binary calls. Use an independent recursion for each expected value."""
from functools import cache
import operator
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

D = Path(__file__).resolve().parent
sys.path.insert(0, str(D.parent / "2026-12-29-column-scans"))
import balance


def program(name, n):
    if name == "fib":
        path = Path(os.environ["EXAMPLES"]) / "yu" / "fib.yu"
        body, sep, _ = path.read_text().partition("my a0 = clock::now()")
        if not sep:
            raise ValueError(path)
        a, b = 0, 1
        for _ in range(n):
            a, b = b, a+b
        return body.removeprefix("use std::time::*\n") + f"say: fib {n}\n", a
    first, second, bound, sign, leaf, x = {
        "equal": (-1, -1, 1, "+", 1, n),
        "rise": (1, 3, 0, "+", None, -n),
        "mix": (-2, -3, 2, "-", None, n),
        "move": (5, 2, 0, "-", None, -n),
        "reverse": (-3, -1, 2, "-", None, n),
        "grow": (-1, -1, 1, "*", 2, n),
    }[name]
    join = {"+": operator.add, "-": operator.sub, "*": operator.mul}[sign]
    test = "<" if first < 0 else ">"
    source = f"""our apply(n:int):int =
    if n {test} {bound}: {'n' if leaf is None else leaf}
    else: apply (n{first:+d}) {sign} apply (n{second:+d})
say: apply ({x})"""

    @cache
    def rec(i):
        if (first < 0 and i < bound) or (first > 0 and i > bound):
            return i if leaf is None else leaf
        return join(rec(i+first), rec(i+second))

    return source + "\n", rec(x)


def prepare(folder, key, mode):
    name, level = key.split("-")
    source, expected = program(name, int(level))
    src = folder / f"{key}.yu"
    src.write_text(source)
    out = src.with_suffix(".out")
    out.write_text(f"{expected}\n")
    return src, out


if __name__ == "__main__":
    balance.COUNT = 16
    if sys.argv[1] == "--inputs":
        for key in sys.argv[3:]:
            prepare(Path(sys.argv[2]), key, "all")
    elif len(sys.argv) == 2:
        balance.report(Path(sys.argv[1]))
    else:
        os.environ.update(YUAMI_CACHE="off", YULANG_CACHE="off")
        with TemporaryDirectory() as tmp:
            balance.measure(Path(tmp), list(map(Path, sys.argv[1:3])),
                            [("all", key) for key in sys.argv[3:]], prepare)

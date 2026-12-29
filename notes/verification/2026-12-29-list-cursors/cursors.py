"""Pairs of full-list inputs and the separately supplied recursive sort."""
import os
from pathlib import Path
import runpy
import sys
from tempfile import TemporaryDirectory

D = Path(__file__).resolve().parent
base = runpy.run_path(str(D.parent / "2026-12-29-list-walks/walk.py"))
balance = base["balance"]

JOIN = """my combine(out, a, b) = case (a,b):
    ([], _) -> out + b
    (_, []) -> out + a
    ([x, ..xs], [y, ..ys]) ->
        if x < y: combine(out+[x],xs,b)
        else: combine(out+[y],a,ys)
"""

COMMON = """my combine(out, a, b) = case (a,b):
    ([], _) -> out
    (_, []) -> out
    ([x, ..xs], [y, ..ys]) ->
        if x == y: combine(out+[x],xs,ys)
        else if x < y: combine(out,xs,b)
        else: combine(out,a,ys)
"""


def prepare(folder, key, mode):
    case, size = key.split("-")
    if case in ("generate", "split", "merge", "sort", "all"):
        return base["prepare"](folder, key, mode)
    n = int(size)
    m = n//2
    a, b = [i*2 for i in range(m)], [i*3 for i in range(n-m)]
    front = rf"""my a = (0..<{m}).map: \i -> i*2
my b = (0..<{n-m}).map: \i -> i*3
"""
    if case == "common":
        loop = COMMON
        answer = sorted(set(a) & set(b))
    elif case == "emptying":
        loop = JOIN
        front = rf"""my a = (0..<{m}).map: \i -> i-{m}
my b = (0..<{n-m}).map: \i -> i
"""
        answer = list(range(-m, n-m))
    elif case == "descending":
        loop = JOIN.replace("x < y", "x > y")
        front = front.replace("i*2", "-2*i").replace("i*3", "-3*i")
        answer = [-x for x in sorted(a+b)]
    else:
        raise ValueError(key)
    path = folder / f"{key}.yu"
    path.write_text(loop + front + "say 0\nmy result = combine([],a,b)\nsay 1\nsay result\n")
    out = path.with_suffix(".out")
    out.write_text(f"0\n1\n{answer}\n")
    return path, out

if __name__ == "__main__":
    balance.COUNT = 16
    if sys.argv[1] == "--inputs":
        for key in sys.argv[3:]:
            prepare(Path(sys.argv[2]), key, "prepared")
    elif len(sys.argv) == 2:
        balance.report(Path(sys.argv[1]))
    else:
        os.environ.update(YUAMI_CACHE="off", YULANG_CACHE="off")
        with TemporaryDirectory() as tmp:
            balance.measure(Path(tmp), list(map(Path, sys.argv[1:3])),
                            [("prepared", key) for key in sys.argv[3:]], prepare)

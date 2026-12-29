"""Count each simulated call and check the complete answer separately."""
from functools import cache
from math import comb
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

D = Path(__file__).resolve().parent
sys.path.insert(0, str(D.parent / "2026-12-29-column-scans"))
import balance


@cache
def branch(x, y, z):
    if y >= x:
        return z, 1, 0
    children = (branch(x-1, y, z), branch(y-1, z, x), branch(z-1, x, y))
    answer, calls, depth = branch(*(c[0] for c in children))
    return (answer, calls + 1 + sum(c[1] for c in children),
            max(depth, 1 + max(c[2] for c in children)))


def prepare(folder, key, mode):
    name, count = key.split("-")
    n = int(count)
    if name == "tak":
        path = Path(os.environ["EXAMPLES"]) / "yu" / "tak.yu"
        body, split, _ = path.read_text().partition("my a0 = clock::now()")
        if not split:
            raise ValueError(path)
        code = body.removeprefix("use std::time::*\n") + f"say: tak({3*n}, {2*n}, {n})\n"
        answer, _, _ = branch(3*n, 2*n, n)
    elif name == "sum":
        code = f"""my total(a:int,n:int):int =
    if n == 0: a
    else: total(a+1,n-1) + total(a-1,n-1)
say: total(7,{n})
"""
        answer = 7 * (1 << n)
    elif name == "binomial":
        code = f"""my choose(n:int,k:int):int =
    if k == 0 or k == n: 1
    else: choose(n-1,k-1) + choose(n-1,k)
say: choose({n},{n//2})
"""
        answer = comb(n, n//2)
    elif name == "three":
        code = f"""my walk(n:int,x:int):int =
    if n == 0: x
    else: walk(n-1,x-1) + walk(n-1,x) + walk(n-1,x+1)
say: walk({n},3)
"""
        answer = 3 ** (n+1)
    else:
        raise ValueError(name)
    src = folder / f"{key}.yu"
    src.write_text(code)
    out = src.with_suffix(".out")
    out.write_text(f"{answer}\n")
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

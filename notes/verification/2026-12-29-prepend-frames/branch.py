"""Compare sibling recursion with shared list tails. No wall clock in the inputs."""
import os
from pathlib import Path
import runpy
import sys
from tempfile import TemporaryDirectory

D = Path(__file__).resolve().parent
base = runpy.run_path(str(D.parent / "2026-12-29-integer-lists/scan.py"))
balance = base["balance"]


def prepare(folder, key, mode):
    name, size = key.split("-")
    n = int(size)
    if name == "queens":
        path = Path(os.environ["EXAMPLES"]) / "yu" / "queens.yu"
        body, split, _ = path.read_text().partition("my a0 = clock::now()")
        if not split:
            raise ValueError(path)
        code = body.removeprefix("use std::time::*\n") + f"say: queens({n},{n},[],1)\n"
        answer = {4: 2, 6: 4, 7: 40, 8: 92, 9: 352, 10: 724, 11: 2680, 12: 14200}[n]
    elif name == "visit":
        code = f"""my weight(a, xs) = case xs:
    [] -> a
    [x, ..rest] -> weight(a*3+x,rest)
my visit(n, xs, b) =
    if n == 0: weight(b,xs)+1
    else: visit(n-1,[n]+xs,b) + visit(n-1,xs,b+1)
say: visit({n},[17, -3],2)
"""
        answer = 0
        for mask in range(1 << n):
            b = 2 + n - mask.bit_count()
            for i in range(n):
                if mask & (1 << i):
                    b = b*3+i+1
            answer += (b*3+17)*3-3+1
    elif name == "member":
        code = f"""my member(x, xs) = case xs:
    [] -> false
    [y, ..rest] -> if x == y: true else: member(x,rest)
my subsets(n, xs, i) =
    if n == 0: 1
    else if member(i,xs): subsets(n-1,xs,1-i)
    else: subsets(n-1,[i]+xs,1-i)+subsets(n-1,xs,1-i)
say: subsets({n},[17, -3],0)
"""
        answer = (n//2+1)*((n+1)//2+1)
    else:
        return base["prepare"](folder, key, mode)
    src = folder / f"{key}.yu"
    src.write_text(code)
    out = src.with_suffix(".out")
    out.write_text(f"{answer}\n")
    return src, out

if __name__ == "__main__":
    balance.COUNT = 16
    if sys.argv[1:2] == ["--blocks"]:
        balance.COUNT = int(sys.argv[2])
        if balance.COUNT < 4 or balance.COUNT % 4:
            raise ValueError("expected a positive multiple of four")
        del sys.argv[1:3]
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

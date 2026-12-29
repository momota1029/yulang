"""Exercise a countdown, its two outputs, and independent sorting stages."""
import os
from pathlib import Path
import runpy
import sys
from tempfile import TemporaryDirectory

D = Path(__file__).resolve().parent
base = runpy.run_path(str(D.parent / "2026-12-29-list-walks/walk.py"))
balance = base["balance"]

CUT = """my cut(out, xs, n) =
    if n == 0: (out,xs)
    else: case xs:
        [] -> (out,[])
        [x, ..rest] -> cut(out+[x],rest,n-1)
"""
SWAP = CUT.replace("(out,xs)", "(xs,out)").replace("(out,[])", "([],out)")


def prepare(folder, key, mode):
    case, size = key.split("-")
    if case in ("generate", "split", "merge", "sort", "all"):
        return base["prepare"](folder, key, mode)
    n = int(size)
    count = {"short": 1, "half": n//2, "swapped": n//2, "full": n,
             "long": n+3, "seeded": n//2}[case]
    helper = SWAP if case == "swapped" else CUT
    start = [34] if case == "seeded" else []
    xs = [i-11 for i in range(n)]
    parts = (start+xs[:count], xs[count:])
    if case == "swapped":
        parts = parts[::-1]
    path = folder / f"{key}.yu"
    path.write_text(helper + rf"""my xs = (0..<{n}).map: \i -> i-11
say 0
my parts = cut({start},xs,{count})
say 1
say parts
say xs
""")
    out = path.with_suffix(".out")
    out.write_text(f"0\n1\n{parts}\n{xs}\n")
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

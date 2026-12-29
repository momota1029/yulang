"""Repeated literal construction, first writes, and the original merge sort."""
from pathlib import Path
import os
import runpy
import sys
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
walk = runpy.run_path(str(here.parent / "2026-12-29-list-walks/walk.py"))
balance = walk["balance"]


def prepare(folder, key, mode):
    op, size = key.split("-")
    n = int(size)
    if op in ("generate", "split", "merge", "sort", "all"):
        return walk["prepare"](folder, key, mode)
    if op in ("empty", "one"):
        arg = "[]" if op == "empty" else "[n]"
        expr = f"loop({n},0)"
        code = f"""my see(xs:list int) = case xs:
    [] -> 1
    [y, ..ys] -> y
my loop(n,s) = if n == 0: s else: loop(n-1,s + see {arg})
"""
        result = n if op == "empty" else n*(n+1)//2
    elif op in ("boxes", "identity", "arithmetic"):
        code = f"my xs = [..1..{n}]\n"
        body = dict(boxes="if x == 1: [x] else: []", identity="x", arithmetic="x*2 + 1")[op]
        expr = f"xs.map \\x -> {body}"
        result = [dict(boxes=([x] if x == 1 else []), identity=x, arithmetic=x*2+1)[op]
                  for x in range(1, n+1)]
    else:
        raise ValueError(key)
    src = folder / f"{key}.yu"
    src.write_text(code + f"say 0\nmy result = {expr}\nsay 1\nsay result\n")
    out = src.with_suffix(".out")
    out.write_text(f"0\n1\n{result}\n")
    return src, out
if __name__ == "__main__":
    balance.COUNT = 16
    if sys.argv[1] == "--blocks":
        balance.COUNT = int(sys.argv[2])
        assert balance.COUNT > 0 and balance.COUNT % 2 == 0
        del sys.argv[1:3]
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

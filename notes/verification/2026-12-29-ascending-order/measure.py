"""Stable permutations, sorted values, medians and ranks over fixed input shapes."""
from pathlib import Path
import os
import statistics
import sys
from tempfile import TemporaryDirectory

D = Path(__file__).resolve().parent
sys.path.insert(0, str(D.parent / "2026-12-29-column-scans"))
import balance


def prepare(folder, key, mode):
    what, shape, size = key.split("-")
    n = int(size)
    if shape in ("ties", "scattered"):
        mod = 1021 if shape == "ties" else 1048573
        expr = f"std::int::mod(i*i*313+17*i,{mod})"
        values = [(i*i*313+17*i) % mod for i in range(n)]
    elif shape == "wrap":
        expr = f"builtin::int_div (std::int::mod(i,{n-1})) 8"
        values = [(i % (n-1)) // 8 for i in range(n)]
    elif shape == "late":
        expr = f"if i == {n-1}: 0 else: builtin::int_div i 8"
        values = [0 if i == n-1 else i//8 for i in range(n)]
    elif shape.startswith("split"):
        k = int(shape[5:])
        assert 0 < k < n
        expr = f"if i < {k}: (builtin::int_div i 8) else: (i-{k}-1)"
        values = [i//8 if i < k else i-k-1 for i in range(n)]
    elif shape == "sorted":
        expr = "builtin::int_div i 8"
        values = [i // 8 for i in range(n)]
    elif shape == "down":
        expr = f"{n}-i"
        values = list(range(n, 0, -1))
    elif shape == "same":
        expr = "i-i"
        values = [0]*n
    else:
        raise ValueError(shape)
    xs = [(x-448)*0.25 for x in values]
    ids = sorted(range(n), key=xs.__getitem__)
    if what == "order":
        result = ids
    elif what == "sorted":
        result = sorted(xs)
    elif what == "median":
        result = statistics.median(xs)
    elif what == "rank":
        result = [None] * n
        start = 0
        while start < n:
            end = start+1
            while end < n and xs[ids[end]] == xs[ids[start]]:
                end += 1
            for j in range(start, end):
                result[ids[j]] = 0.5*(start+1+end)
            start = end
    else:
        raise ValueError(what)
    src, out = [folder / f"{key}.{suffix}" for suffix in ("yu", "out")]
    src.write_text(rf"""use std::stats::*
my xs = (0..<{n}).map: \i -> (({expr})-448)*0.25
say 0
my p = {what} xs
say 1
say p
""")
    out.write_text(f"0\n1\n{result}\n")
    return src, out


if __name__ == "__main__":
    if sys.argv[1] == "--inputs":
        for key in sys.argv[3:]:
            prepare(Path(sys.argv[2]), key, "prepared")
    else:
        balance.COUNT = int(sys.argv[1])
        if len(sys.argv) == 3:
            balance.report(Path(sys.argv[2]))
        else:
            os.environ.update(YUAMI_CACHE="off", YULANG_CACHE="off")
            with TemporaryDirectory() as tmp:
                balance.measure(Path(tmp), list(map(Path, sys.argv[2:4])),
                                [("prepared", key) for key in sys.argv[4:]], prepare)

"""Partition a prefix of the selection tree once, then answer adjacent ranks."""
from pathlib import Path
import runpy
import sys

D = Path(__file__).resolve().parent
driver = runpy.run_path(str(D.parent / "2026-12-29-quantile-positions/positions.py"))
other = driver["other"]
def task(folder, key, mode):
    if not key.startswith("repeat"):
        return driver["task"](folder, key, mode)
    n, shape, size = key[6:].split("-")
    source, out = driver["task"](folder, "median-" + shape + "-" + size, mode)
    ps = [0.5] * int(n)
    s = folder / (key + ".yu")
    s.write_text(source.read_text().replace("my p = median xs", f"my p = quantiles {ps} xs"))
    target = s.with_suffix(".out")
    target.write_text("0\n1\n[" + ", ".join([out.read_text().splitlines()[-1]] * int(n)) + "]\n")
    return s, target

LEAF = r"""
my point xs n k t =
    if t == 0.0 and k == 0: earliest_min xs
    else if k == n-1: latest_max xs
    else:
        my (ys,i) = narrow xs k (if t == 0.0: k else: k+1)
        short_value i t (\j -> ys[j])
"""

SHARE = r"""
my leaf (xs:list float) =
    my n = builtin::length xs
    \k t -> point xs n k t

my split_reader child (xs:list float) =
    my n = builtin::length xs
    if n < 512:
        \k t -> point xs n k t
    else:
        my step = builtin::int_div n 4
        my pivot = pivot_value xs[step] xs[2*step] xs[3*step]
        my left = xs.fold []: \a x -> if x < pivot: a+[x] else: a
        my right = xs.fold []: \a x -> if x > pivot: a+[x] else: a
        my lo = builtin::length left
        my hi = n - builtin::length right
        my zeroes = if pivot == 0.0: xs.fold [] (\a x -> if x == pivot: a+[x] else: a) else: []
        my at j =
            if j < lo: latest_max left
            else if not (j < hi): earliest_min right
            else if pivot == 0.0: zeroes[j-lo]
            else: pivot
        my lower = child left
        my higher = child right
        \k t ->
            if not (k < hi): higher (k-hi) t
            else if (if t == 0.0: k else: k+1) < lo: lower k t
            else: short_value k t at
"""

PREPARE = r"""
my prepare count xs =
    my n = builtin::length xs
    my read = LEVELS xs
    \p ->
        my (k,t) = short_position p n
        read k t
"""


def variant(path):
    src = path.read_text()
    num = (path.parent / "numeric.yu").read_text()
    pos = src[src.index("my short_position"):src.index("// Beyond the contiguous")]
    get = src[src.index("my short_value"):src.index("our quantile_sorted")]
    select = src[src.index("my mixed_keys"):src.index("-- 確率の列 ps")]
    interp = num[num.index("our interpolate_value"):num.index("// Every finite")].replace("our ", "my ")
    def local(order, name):
        if name in ("index", "few"):
            reader = driver["INDEX"]
            if name == "few":
                reader = reader.replace("count < 2", "count < 65")
        else:
            reader = LEAF + SHARE
            child = "leaf"
            for i in range(int(name)):
                reader += f"\nmy level_{i} ys = split_reader {child} ys\n"
                child = f"level_{i}"
            reader += PREPARE.replace("LEVELS", child)
        return order + "\n" + pos + interp + get + select + driver["COMMON"] + reader + driver["CALL"]
    return local


if __name__ == "__main__":
    trial = len(sys.argv) > 2 and not sys.argv[1].startswith("--")
    other["run"](task, variant(Path(sys.argv[2])) if trial else None)

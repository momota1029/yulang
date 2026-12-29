"""Measure the stable position(s) needed for one type-7 quantile."""
import os
from pathlib import Path
import runpy
import sys
from tempfile import TemporaryDirectory

D = Path(__file__).resolve().parent
other = runpy.run_path(str(D.parent / "2026-12-29-descending-order/direction.py"))

PARTITION = r"""
my pivot_value a b c =
    if a < b:
        if b < c: b
        else if a < c: c
        else: a
    else:
        if a < c: a
        else if b < c: c
        else: b

my narrow (xs:list float) first finish =
    my n = builtin::length xs
    my $remaining = 8*n
    my $base = 0
    my $values = xs
    for _ in 0..<n:
        my ys = $values
        my m = builtin::length ys
        if m < 128 or m > $remaining: last
        &remaining -= m
        my pivot = pivot_value ys[0] ys[builtin::int_div m 2] ys[m-1]
        my left = ys.fold []: \a x -> if x < pivot: a+[x] else: a
        my lo = $base + builtin::length left
        if finish < lo: &values = left
        else:
            my right = ys.fold []: \a x -> if x > pivot: a+[x] else: a
            my hi = $base + m - builtin::length right
            if not (first < hi):
                &values = right
                &base = hi
            else:
                if not (first < lo) and finish < hi:
                    &values = ys.fold []: \a x -> if x == pivot: a+[x] else: a
                    &base = lo
                last
    (sorted $values, first-$base)
"""

SINGLE = r"""
my point xs k =
    my (ys,i) = narrow xs k k
    ys[i]

my choose_point xs k t =
    my a = point xs k
    if t == 0.0: a
    else: interpolate_value a (point xs (k+1)) t
"""
PAIR = r"""
my choose_point xs k t =
    my (ys,i) = narrow xs k (if t == 0.0: k else: k+1)
    my a = ys[i]
    if t == 0.0: a
    else: interpolate_value a ys[i+1] t
"""
ORIGINAL = r"""
my choose_point xs k t =
    my ys = sorted xs
    my a = ys[k]
    if t == 0.0: a
    else: interpolate_value a ys[k+1] t
"""
CALL = """
my quantile p xs =
    my (k,t) = short_position p (builtin::length xs)
    choose_point xs k t
my median xs = quantile 0.5 xs
"""


EXTREMA = r"""
my earliest_min xs = xs.fold xs[0]: \a b -> if b < a: b else: a
my latest_max xs = xs.fold xs[0]: \a b -> if a > b: a else: b
"""
EDGE = r"""                my at j =
                    if j < lo: latest_max left
                    else if j < hi:
                        if pivot == 0.0:
                            my zeroes = ys.fold []: \a x -> if x == pivot: a+[x] else: a
                            zeroes[j-lo]
                        else: pivot
                    else: earliest_min right
                &values = if first == finish: [at first] else: [at first, at finish]
                &base = first
                last
"""
PROBE = r"""
my mixed_keys xs n =
    my step = builtin::int_div n 9
    my $up = 0
    my $down = 0
    for i in 1..<9:
        my a = xs[(i-1)*step]
        my b = xs[i*step]
        if a < b: &up += 1
        if b < a: &down += 1
    $up > 1 and $down > 1

my choose_point xs k t =
    my n = builtin::length xs
    if n < 2048: all_points xs k t
    else if t == 0.0 and k == 0: earliest_min xs
    else if k == n-1: latest_max xs
    else if mixed_keys xs n: pair_points xs k t
    else: all_points xs k t
"""


def adaptive():
    left = PARTITION.index("                if not (first < lo)")
    end = PARTITION.index("    (sorted $values", left)
    src = PARTITION[:left] + EDGE + PARTITION[end:]
    src = src.replace("my pivot = pivot_value ys[0] ys[builtin::int_div m 2] ys[m-1]",
                      "my step = builtin::int_div m 4\n        my pivot = pivot_value ys[step] ys[2*step] ys[3*step]")
    return (EXTREMA + src + ORIGINAL.replace("choose_point", "all_points")
            + PAIR.replace("choose_point", "pair_points") + PROBE)


def variant(path):
    src = path.read_text()
    num = (path.parent / "numeric.yu").read_text()
    pos = src[src.index("my short_position"):src.index("// Beyond the contiguous")]
    interp = num[num.index("our interpolate_value"):num.index("// Every finite")].replace("our ", "my ")
    build = {"before": ORIGINAL, "single": PARTITION + SINGLE, "pair": PARTITION + PAIR,
             "adaptive": adaptive(),
             "balanced": adaptive().replace("n 9", "n 17").replace("1..<9", "1..<17")}

    def local(order, name):
        return (order + "\nmy sorted(xs: list float) = (order xs).map: \\i -> xs[i]\n"
                + pos + interp + build[name] + CALL)

    return local


def task(folder, key, mode):
    what, shape, size = key.split("-")
    n = int(size)
    if shape == "peak":
        assert what == "median" and n % 4 == 0
        path = folder / f"{key}.yu"
        path.write_text(rf"""use std::stats::*
my xs = (0..<{n}).map: \i -> ((if i < {n//2}: i else: {n-1}-i)-448)*0.25
say 0
my p = median xs
say 1
say p
""")
        out = path.with_suffix(".out")
        out.write_text(f"0\n1\n{(n//4-0.5-448)*0.25}\n")
        return path, out
    source, result = other["library"](folder, f"median-{shape}-{size}", mode)
    if what == "median":
        return source, result
    assert shape in ("ties", "scattered")
    modulus = 1021 if shape == "ties" else 1048573
    values = sorted(((i*i*313+17*i) % modulus-448)*0.25 for i in range(n))
    p = {"low": 0.0, "quarter": 0.25, "high": 1.0}[what]
    h = (n-1)*p
    k = int(h)
    a = values[k]
    value = a if h == k else a + (h-k)*(values[k+1]-a)
    src = folder / f"{key}.yu"
    src.write_text(source.read_text().replace("my p = median xs", f"my p = quantile {p} xs"))
    out = src.with_suffix(".out")
    out.write_text(f"0\n1\n{value}\n")
    return src, out


if __name__ == "__main__":
    if sys.argv[1] == "--repeat":
        balance = other["probe"].balance
        balance.COUNT = 48
        if len(sys.argv) == 3:
            balance.report(Path(sys.argv[2]))
        else:
            os.environ.update(YUAMI_CACHE="off", YULANG_CACHE="off")
            with TemporaryDirectory() as tmp:
                balance.measure(Path(tmp), list(map(Path, sys.argv[2:4])),
                                [("prepared", key) for key in sys.argv[4:]], task)
        sys.exit(0)
    experiment = len(sys.argv) > 2 and not sys.argv[1].startswith("--")
    other["run"](task, variant(Path(sys.argv[2])) if experiment else None)

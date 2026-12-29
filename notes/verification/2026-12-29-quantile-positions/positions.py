"""Compare gathering all values, reading through a permutation, and selecting a few ranks."""
from pathlib import Path
import runpy
import sys

D = Path(__file__).resolve().parent
other = runpy.run_path(str(D.parent / "2026-12-29-descending-order/direction.py"))
quantile = runpy.run_path(str(D.parent / "2026-12-29-quantile-selection/edges.py"))["quantile"]

COMMON = r"""
my sorted(xs: list float) = (order xs).map: \i -> xs[i]
my at_rank p n get =
    my (k,t) = short_position p n
    short_value k t get

my select_point xs n p =
    my (k,t) = short_position p n
    if t == 0.0 and k == 0: earliest_min xs
    else if k == n-1: latest_max xs
    else:
        my (ys,i) = narrow xs k (if t == 0.0: k else: k+1)
        short_value i t (\j -> ys[j])
"""

FULL = r"""
my prepare count xs =
    my n = builtin::length xs
    if count == 1 and n > 2047 and mixed_keys xs n:
        \p -> select_point xs n p
    else:
        my values = (order xs).map: \i -> xs[i]
        \p -> at_rank p n (\i -> values[i])
"""

INDEX = r"""
my prepare count xs =
    my n = builtin::length xs
    if count < 2 and n > 2047 and mixed_keys xs n:
        \p -> select_point xs n p
    else:
        my ids = order xs
        \p -> at_rank p n (\i -> xs[ids[i]])
"""

SAMPLED = r"""
my prepare count xs =
    my n = builtin::length xs
    my prefix = first_drop xs n
    if prefix == n:
        \p -> at_rank p n (\i -> xs[i])
    else if count < 2 and n > 2047 and mixed_keys xs n:
        \p -> select_point xs n p
    else:
        my ids = indices xs n prefix
        \p -> at_rank p n (\i -> xs[ids[i]])
"""


def split(src):
    a = src.index("    // With finite keys")
    b = src.index("    // A descending", a)
    c = src.index("// With a long descending", b)
    return (src[:a] + """    my n = builtin::length xs
    indices xs n (first_drop xs n)

my first_drop xs n =
""" + src[a:b].replace("    my n = builtin::length xs\n", "") + """    $prefix

my indices xs n prefix =
""" + src[b:c].replace("$prefix", "prefix") + src[c:])


CALL = r"""
my median xs =
    my at = prepare 1 xs
    at 0.5

my quantiles ps xs =
    my at = prepare (builtin::length ps) xs
    ps.map: \p -> at p

my iqr xs =
    my at = prepare 2 xs
    (at 0.75) - (at 0.25)
"""


def variant(path):
    src = path.read_text()
    num = (path.parent / "numeric.yu").read_text()
    pos = src[src.index("my short_position"):src.index("// Beyond the contiguous")]
    get = src[src.index("my short_value"):src.index("our quantile_sorted")]
    select = src[src.index("my mixed_keys"):src.index("-- 数値列を一度")]
    interp = num[num.index("our interpolate_value"):num.index("// Every finite")].replace("our ", "my ")
    builds = {"full": FULL, "index": INDEX, "sampled": SAMPLED,
              "few": INDEX.replace("count < 2", "count < 33")}

    def local(order, name):
        if name == "sampled":
            order = split(order)
        return order + "\n" + pos + interp + get + select + COMMON + builds[name] + CALL
    return local


def task(folder, key, mode):
    case, shape, size = key.split("-")
    n = int(size)
    if case == "median":
        return other["library"](folder, key, mode)
    path, _ = other["library"](folder, "median-" + shape + "-" + size, mode)
    if shape in ("scattered", "ties"):
        mod = 1021 if shape == "ties" else 1048573
        data = [(i*i*313+17*i) % mod for i in range(n)]
    elif shape == "sorted":
        data = [i//8 for i in range(n)]
    elif shape == "late":
        data = [0 if i == n-1 else i//8 for i in range(n)]
    else:
        raise ValueError(shape)
    ordered = sorted((v-448)*0.25 for v in data)
    if case == "iqr":
        expr = "iqr xs"
        answer = quantile(ordered, 0.75)-quantile(ordered, 0.25)
    else:
        m = int(case.removeprefix("q"))
        ps = [((i*13+7) % 32)/32.0 for i in range(m)]
        expr = f"quantiles {ps} xs"
        answer = [quantile(ordered, p) for p in ps]
    src = folder / f"{key}.yu"
    src.write_text(path.read_text().replace("my p = median xs", f"my p = {expr}"))
    out = src.with_suffix(".out")
    out.write_text(f"0\n1\n{answer}\n")
    return src, out


if __name__ == "__main__":
    trial = len(sys.argv) > 2 and not sys.argv[1].startswith("--")
    other["run"](task, variant(Path(sys.argv[2])) if trial else None)

"""Compare integer translations over real data with a fixed logical length."""
from pathlib import Path
import os
import sys
from tempfile import TemporaryDirectory
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "2026-12-29-column-scans"))
import balance

SIZE = 200000
CASES = ("direct", "shift", "reverse", "difference", "ends", "identity",
         "scattered", "selection", "neighbors", "checked")


def prepare(folder, case, mode, n=SIZE):
    ids = list(range(n))
    axis = f"(0..<{n})"
    base = rf"""my xs = (0..<{n+3}).map: \i -> std::int::mod(i,1021)*0.25-112.0
my n = (builtin::length xs)-3
"""
    if case in ("identity", "scattered"):
        base += rf"""my ids = (0..<n).map: \i -> std::int::mod(i*131071,n)
"""
        ids = [i*131071 % n for i in ids]
        axis = "ids"

    def x(i):
        assert 0 <= i < n+3
        return (i % 1021)*0.25 - 112.0

    expr = {
        "direct": ("xs[i]", lambda i: x(i)),
        "identity": ("xs[i]", lambda i: x(i)),
        "shift": ("xs[i+3]", lambda i: x(i+3)),
        "reverse": ("xs[n-1-i]", lambda i: x(n-1-i)),
        "difference": ("xs[i+1]-xs[i]", lambda i: x(i+1)-x(i)),
        "ends": ("xs[i]-xs[n-1-i]", lambda i: x(i)-x(n-1-i)),
        "scattered": ("xs[n+2-i]", lambda i: x(n+2-i)),
    }
    if case in expr:
        formula, value = expr[case]
        body = rf"my p = {axis}.map: \i -> {formula}"
        values = [value(i) for i in ids]
    elif case == "selection":
        base += r"""my add a i = if xs[i] > -10.0: a+[xs[n-1-i]] else: a
"""
        body = "my p = (0..<n).fold [] add"
        values = [x(n-1-i) for i in ids if x(i)>-10]
    else:
        if case == "neighbors":
            body = r"my p = (1..<n+1).fold 0.0: \s i -> s + xs[i+1] - xs[i-1]"
        elif case == "checked":
            body = """my $total = 0.0
for i in 1..<n+1:
    &total = $total + xs[i+1] - xs[i-1]
my p = $total"""
        else:
            raise ValueError(case)
        values = sum(x(i+2)-x(i) for i in ids)

    if mode == "full" or not isinstance(values, list):
        show, expected = "say p", str(values)
    else:
        k = len(values)
        show = f"say (builtin::length p,p[0],p[{k//2}],p[{k-1}])"
        expected = str((k, values[0], values[k//2], values[k-1]))
    src = folder / f"{case}.yu"
    out = src.with_suffix(".out")
    src.write_text(f"{base}say 0\n{body}\nsay 1\n{show}\n")
    out.write_text(f"0\n1\n{expected}\n")
    return src, out


if __name__ == "__main__":
    if sys.argv[1] in ("--full", "--inputs"):
        for case in sys.argv[4:] or CASES:
            prepare(Path(sys.argv[2]), case, "full" if sys.argv[1] == "--full" else "prepared", int(sys.argv[3]))
    else:
        balance.COUNT = int(sys.argv[1])
        if len(sys.argv) == 3:
            balance.report(Path(sys.argv[2]))
        else:
            os.environ.update(YUAMI_CACHE="off", YULANG_CACHE="off")
            cases = sys.argv[4:] or CASES
            with TemporaryDirectory() as tmp:
                balance.measure(Path(tmp), list(map(Path, sys.argv[2:4])),
                                [("prepared", c) for c in cases], prepare)

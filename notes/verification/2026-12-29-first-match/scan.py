"""First matching index and public functions, excluding input creation."""
import os
from pathlib import Path
import runpy
import sys
from tempfile import TemporaryDirectory

D = Path(__file__).resolve().parent
base = runpy.run_path(str(D.parent / "2026-12-29-ascending-order/measure.py"))
balance, library = base["balance"], base["prepare"]


def prepare(folder, key, mode):
    if key.startswith(("order-", "rank-", "median-")):
        return library(folder, key, mode)
    case, size = key.split("-")
    n = int(size)
    jump = {"early": 2, "middle": n//2, "end": n-1}.get(case, n)
    value = "i" if case == "signed" else "(i-500)*0.5"
    if jump < n:
        value = f"if i == {jump}: -512.0 else: {value}"
    test = {
        "pair": "xs[i] < xs[i-1]",
        "early": "xs[i] < xs[i-1]",
        "middle": "xs[i] < xs[i-1]",
        "end": "xs[i] < xs[i-1]",
        "signed": "xs[i-1] > xs[i]",
        "scalar": "xs[i] == limit",
        "guard": "xs[i] < xs[i-1] or xs[i] == limit",
    }[case]
    src = folder / f"{key}.yu"
    src.write_text(rf"""my find xs n limit =
    my $found = n
    for i in 1..<n:
        if {test}:
            &found = i
            last
    $found
my xs = (0..<{n}).map: \i -> {value}
say 0
my p = find xs {n} (-513.0)
say 1
say p
""")
    out = src.with_suffix(".out")
    out.write_text(f"0\n1\n{jump}\n")
    return src, out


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

"""Timed kernels and separate inputs for an instruction or path count."""
import os
from pathlib import Path
import runpy
import sys
from tempfile import TemporaryDirectory

D = Path(__file__).resolve().parent
base = runpy.run_path(str(D.parent / "2026-12-29-ascending-order/measure.py"))
balance, library = base["balance"], base["prepare"]


def prepare(folder, key, mode):
    if key.startswith("order-"):
        return library(folder, key, mode)
    case, size = key.split("-")
    n = int(size)
    nums = [i*i + 1 for i in range(n)]
    if case == "choose":
        # Only the left arm reuses the same index slot.
        expr = "if xs[i] < xs[n-i-1]: xs[i] else: xs[n-i-1]"
        result = [min(x, y) for x, y in zip(nums, reversed(nums))]
    else:
        count = {"one": 1, "four": 4, "wide": 36}[case]
        expr = " + ".join(["xs[i]"] * count)
        result = [x * count for x in nums]
    src = folder / f"{key}.yu"
    src.write_text(rf"""my compute(xs:list int, n:int) =
    my $out:array int = [..(0..<n)]
    for i in 0..<n:
        &out[i] = {expr}
    $out
my values = (0..<{n}).map: \i -> i*i+1
say 0
my p = compute(values,{n})
say 1
say p
""")
    expected = src.with_suffix(".out")
    expected.write_text(f"0\n1\n{result}\n")
    return src, expected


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

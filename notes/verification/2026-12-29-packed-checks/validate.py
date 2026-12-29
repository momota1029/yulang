"""Prepare single guards, fallback cases, and public statistical calls."""
import os
from pathlib import Path
import runpy
import sys
from tempfile import TemporaryDirectory

D = Path(__file__).resolve().parent
base = runpy.run_path(str(D.parent / "2026-12-29-first-match/scan.py"))
balance = base["balance"]


def prepare(folder, key, mode):
    if key.startswith(("order-", "rank-", "median-")):
        return base["prepare"](folder, key, mode)
    case, size = key.split("-")
    n = int(size)
    value = "i-500" if case in ("integer", "sum") else "(i-500)*0.5"
    # Intervals that include the zero of a denominator cannot
    # certify finiteness. None of the discrete rows divides by zero.
    if case in ("finite", "real", "two"):
        value = f"1.0/(i-{n//2}-0.5)"
    test = {
        "certified": "not (x-x == 0.0)",
        "finite": "not (x-x == 0.0)",
        "real": "x < -251.0",
        "integer": "x < -501",
        "two": "x < -251.0",
        "sum": "",
        "difference": "not (xs[i]-ys[i] == 0.0)",
    }[case]
    rows = f"my xs = (0..<{n}).map: \\i -> {value}"
    result = 7
    if case == "sum":
        result = n*(n-1)//2 - n*500
        body = """my $sum = 0
for x in xs:
    &sum += x
my p = $sum"""
    else:
        header = "for x in xs:"
        if case == "difference":
            header = f"for i in 0..<{n}:"
            rows += f"\nmy ys = (0..<{n}).map: \\i -> (i-500)/2.0"
        body = f'{header}\n    if {test}: builtin::abort "invalid"'
        if case == "two":
            body += '\n    if x > 200000.0: builtin::abort "too large"'
        body += "\nmy p = 7"
    src = folder / f"{key}.yu"
    src.write_text(f"{rows}\nsay 0\n{body}\nsay 1\nsay p\n")
    out = src.with_suffix(".out")
    out.write_text(f"0\n1\n{result}\n")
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
            prepare(Path(sys.argv[2]), key, "prepared")
    elif len(sys.argv) == 2:
        balance.report(Path(sys.argv[1]))
    else:
        os.environ.update(YUAMI_CACHE="off", YULANG_CACHE="off")
        with TemporaryDirectory() as tmp:
            balance.measure(Path(tmp), list(map(Path, sys.argv[1:3])),
                            [("prepared", key) for key in sys.argv[3:]], prepare)

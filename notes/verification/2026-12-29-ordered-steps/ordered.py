"""A reduction with two successive rounded operations in each row."""
from pathlib import Path
import os
import sys
from tempfile import TemporaryDirectory
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "2026-12-29-column-scans"))
import balance

CASES = ("neighbors", "local", "reverse", "product", "pairs", "single")


def prepare(folder, name, mode, n=200000):
    base = rf"""my xs = (0..<{n+2}).map: \i -> std::int::mod(i,1021)*0.25-112.0
my ys = (0..<{n+2}).map: \i -> if std::int::mod(i,2)>0: -1.0 else: 1.0
my n = (builtin::length xs)-2"""
    case = {
        "neighbors": ("s + xs[i+1] - xs[i-1]", lambda s, x, y, t: s + y - x),
        "reverse": ("xs[i-1] - (xs[i+1] - s)", lambda s, x, y, t: x - (y - s)),
        "product": ("s * ys[i] + xs[i+1]", lambda s, x, y, t: s * t + y),
        "pairs": ("s + (xs[i+1] - xs[i-1])", lambda s, x, y, t: s + (y - x)),
        "single": ("s + xs[i+1]", lambda s, x, y, t: s + y),
    }
    # Every input is a multiple of 0.25 and the sums fit in binary64.
    expr, step = case["neighbors" if name == "local" else name]
    if name != "product":
        base = "\n".join(line for line in base.splitlines() if not line.startswith("my ys"))
    if name == "local":
        base += """
my run n xs =
    my $s = 0.0
    for i in 1..<(n+1):
        &s = $s + xs[i+1] - xs[i-1]
    $s"""
        body = "my p = run n xs"
    else:
        body = rf"my p = (1..<(n+1)).fold 0.0: \s i -> {expr}"
    def x(i):
        return (i % 1021) * 0.25 - 112.0
    v = 0.0
    for i in range(1, n+1):
        v = step(v, x(i-1), x(i+1), -1.0 if i % 2 else 1.0)
    src, out = (folder / f"{name}.{end}" for end in ("yu", "out"))
    src.write_text(f"{base}\nsay 0\n{body}\nsay 1\nsay p\n")
    out.write_text(f"0\n1\n{v}\n")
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

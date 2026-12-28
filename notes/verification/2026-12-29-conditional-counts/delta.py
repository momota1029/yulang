"""Masked updates with a different operand on every row."""
from pathlib import Path
import os
import sys
from tempfile import TemporaryDirectory
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "2026-12-29-column-scans"))
import balance

CASES = ("take", "skip", "right", "scale", "items", "grow")


def prepare(folder, name, mode, n=200000):
    expr = "std::int::mod(i,1021)*0.25-112.0"
    xs = [(i%1021)*0.25-112.0 for i in range(n)]
    base = rf"""my xs = (0..<{n}).map: \i -> {expr}
my n = builtin::length xs"""
    body = {
        "take": """my $s = 17.0
for i in 0..<n:
    if xs[i]>0.0: &s = $s+xs[i]
my p = $s""",
        "skip": r"""my p = xs.fold 17.0: \s x -> if x>0.0: s else: s-x""",
        "right": """my $s = 17.0
for i in 0..<n:
    if xs[i]<0.0: &s = xs[i]-$s
my p = $s""",
        "scale": """my $s = 1.0
for i in 0..<n:
    if xs[i]>0.0: &s = $s*signs[i]
my p = $s""",
        "items": r"""my p = ids.fold 17: \s x -> if x>100: s+x else: s""",
        "grow": r"""my p = xs.fold 17.0: \s x -> if x>0.0: s+1.0 else: s""",
    }[name]
    if name == "scale":
        base += r"""
my signs = (0..<n).map: \i -> if std::int::mod(i,7)>2: 1.0 else: -1.0"""
    if name == "items":
        base += r"""
my ids = (0..<n).map: \i -> std::int::mod(i,1021)-448"""
    v = {"scale": 1.0, "items": 17}.get(name, 17.0)
    for i,x in enumerate(xs):
        if name == "take" and x>0.0:
            v += x
        if name == "skip" and x<=0.0:
            v -= x
        if name == "right" and x<0.0:
            v = x-v
        if name == "scale" and x>0.0 and i%7<=2:
            v = -v
        if name == "items" and 4*x>100:
            v += int(4*x)
        if name == "grow" and x>0.0:
            v += 1.0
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

"""Conditional real sums with sparse, dense and irregular predicates."""
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0,str(Path(__file__).resolve().parent.parent / "2026-12-29-conditional-counts"))
import delta
from delta import balance

CASES = ("take", "skip", "right", "noise", "dense", "empty", "rare", "alt",
         "scale", "items", "grow")


def prepare(folder, name, mode, n=200000):
    if name in delta.CASES:
        return delta.prepare(folder, name, mode, n)
    expr, mod = {
        "noise": ("i*i*313", 104729),
        "alt": ("i", 2),
    }.get(name, ("i", 1021))
    shift = {"dense": -1, "empty": mod, "rare": mod-2}.get(name, (mod-1)//2)
    def value(i):
        return ((i*i*313 if name == "noise" else i) % mod - shift)*0.25
    total = 17.0
    for i in range(n):
        x = value(i)
        if x > 0.0:
            total += x
    src, out = (folder / f"{name}.{ext}" for ext in ("yu", "out"))
    op = f"-{shift}" if shift >= 0 else f"+{-shift}"
    src.write_text(rf"""my xs = (0..<{n}).map: \i -> (std::int::mod({expr},{mod}){op})*0.25
say 0
my p = xs.fold 17.0: \s x -> if 0.0<x: s+x else: s
say 1
say p
""")
    out.write_text(f"0\n1\n{total}\n")
    return src, out


if __name__ == "__main__":
    if sys.argv[1] == "--inputs":
        for case in sys.argv[4:] or CASES:
            prepare(Path(sys.argv[2]), case, "prepared", int(sys.argv[3]))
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

"""Vary the first gap and the density of the two masks independently."""
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

V = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(V / "2026-12-29-column-scans"))
sys.path.insert(0, str(Path.cwd() / "tools/script-time"))
from balance import measure, report
import summaries
import extra

SIZE = 200000
MASKS = {
    "none": ("i < 0", "i < 0", lambda i: False),
    "all_ok": ("i > -1", "i < 200000", lambda i: True),
    "tail": ("i < 199999", "i < 200000", lambda i: i < 199999),
    "middle": ("i < 100000", "i < 170000", lambda i: i < 100000),
    "one": ("i == 1", "i < 100000", lambda i: i == 1),
    "rare": ("std::int::mod(i,89) == 1", "i > 400", lambda i: i % 89 == 1 and i > 400),
    "many": ("not (std::int::mod(i,89) == 1)", "i < 199900",
             lambda i: i % 89 != 1 and i < 199900),
}


def mask(folder, case, full):
    src = folder / (case + ".yu")
    out = src.with_suffix(".out")
    left, right, keep = MASKS[case]
    ids = [i for i in range(SIZE) if keep(i)]
    n = len(ids)
    data = rf"""use std::stats::*
my xs = (0..<200000).map: \i -> 0.25*i-1024.0
my ys = (0..<200000).map: \i -> 1.0+i*0.0625
my l = (0..<200000).map: \i -> {left}
my r = (0..<200000).map: \i -> {right}
say 0
my p = complete_pairs l r xs ys
say 1
"""

    def x(i):
        return 0.25*i-1024.0

    def y(i):
        return 1.0+i*0.0625

    if full or not n:
        data += "say p.x\nsay p.y\n"
        expected = str([x(i) for i in ids]) + "\n" + str([y(i) for i in ids])
    else:
        data += f"say (builtin::length p.x, builtin::length p.y, p.x[0], p.y[{n//2}], p.x[{n-1}])\n"
        expected = str((n, n, x(ids[0]), y(ids[n//2]), x(ids[-1])))
    src.write_text(data)
    out.write_text("0\n1\n" + expected + "\n")
    return src, out


def prepare(folder, case, mode):
    if case in MASKS:
        return mask(folder, case, False)
    if mode == "shuffle":
        return extra.prepare(folder, case)
    return summaries.prepare(folder, case, mode != "all")


if __name__ == "__main__":
    if len(sys.argv) == 2:
        report(Path(sys.argv[1]))
    elif sys.argv[1] == "--full":
        for name in MASKS:
            mask(Path(sys.argv[2]), name, True)
    else:
        os.environ.update(YUAMI_CACHE="off", YULANG_CACHE="off")
        tasks = [("prepared", name) for name in ["pairs", "permuted_pairs", *MASKS, "wvar"]]
        tasks += [("shuffle", "wvar"), ("all", "pairs"), ("all", "wvar")]
        with TemporaryDirectory() as tmp:
            measure(Path(tmp), list(map(Path, sys.argv[1:3])), tasks, prepare)

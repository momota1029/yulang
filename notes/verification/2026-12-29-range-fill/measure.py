"""Closed intervals producing a constant or a value depending on the current item."""
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

D = Path(__file__).resolve().parent
sys.path.insert(0, str(D.parent / "2026-12-29-column-scans"))
import balance

def prepare(folder, key, mode):
    case, size = key.split("-")
    n = int(size)
    src = folder / f"{key}.yu"
    out = src.with_suffix(".out")
    task, result = {
        "int": ("v", [n+1]*n),
        "bool": ("i < n", ["true"]*n),
        "real": ("r", [-0.0]*n),
        "mixed": ("if i < 3: v else: n", [n+1]*3 + [n]*(n-3)),
        "shift": ("i+v", list(range(n+1, 2*n+1))),
        "append": (None, [n+1]*n),
    }[case]
    body = (rf"(0..<n).map: \i -> {task}" if task is not None
            else r"(0..<n).fold []: \s i -> s+[v]")
    src.write_text(f"""
my create(n:int, r:float) =
    my v = n+1
    {body}
say 0
my p = create({n},-0.0)
say 1
say p
""")
    out.write_text("0\n1\n[" + ", ".join(map(str, result)) + "]\n")
    return src, out


if __name__ == "__main__":
    balance.COUNT = 24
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

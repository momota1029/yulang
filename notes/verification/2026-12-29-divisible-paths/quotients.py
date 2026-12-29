"""Generate signed quotient paths with independent truncation and expected results."""
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

D = Path(__file__).resolve().parent
sys.path.insert(0, str(D.parent / "2026-12-29-column-scans"))
import balance

CASES = {
    "equal": (8, 8, 0, False),
    "smaller": (8, 2, 0, False),
    "larger": (8, 16, 0, False),
    "odd": (4, 3, 0, False),
    "offset": (4, 2, 1, False),
    "opposite": (4, 4, 0, True),
}


def prepare(folder, key, mode):
    name, size = key.split("-")
    n = int(size)
    mask, d, delta, other = CASES[name]
    term = f"total + std::int::div {'(x+1)' if delta else 'x'} {d}"
    yes, no = ("total", term) if other else (term, "total")
    source = f"""my count(x:int,n:int,total:int):int =
    if n == 0: total
    else if std::int::mod x {mask} == 0: count(x+1,n-1,{yes})
    else: count(x+1,n-1,{no})
my run size =
    my $s = 0
    for i in (-size)..<size: &s = $s + count(i,128,0)
    $s
say: run {n}
"""

    def quotient(x):
        return abs(x) // d if x >= 0 else -(abs(x) // d)

    expected = sum(quotient(i + j + delta)
                   for i in range(-n, n) for j in range(128)
                   if ((i + j) % mask == 0) != other)
    src = folder / f"{key}.yu"
    src.write_text(source)
    answer = src.with_suffix(".out")
    answer.write_text(f"{expected}\n")
    return src, answer


if __name__ == "__main__":
    balance.COUNT = 16
    if sys.argv[1] == "--inputs":
        for key in sys.argv[3:]:
            prepare(Path(sys.argv[2]), key, "all")
    elif len(sys.argv) == 2:
        balance.report(Path(sys.argv[1]))
    else:
        os.environ.update(YUAMI_CACHE="off", YULANG_CACHE="off")
        with TemporaryDirectory() as tmp:
            balance.measure(Path(tmp), list(map(Path, sys.argv[1:3])),
                            [("all", key) for key in sys.argv[3:]], prepare)

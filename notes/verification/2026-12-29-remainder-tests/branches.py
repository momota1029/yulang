"""Generate signed and unsigned-input divisibility tests and expected results."""
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

D = Path(__file__).resolve().parent
sys.path.insert(0, str(D.parent / "2026-12-29-column-scans"))
import balance

CASES = {
    "positive": (8, 0, False),
    "negative": (-8, 0, False),
    "reverse": (4, 0, True),
    "odd": (5, 0, False),
    "value": (8, -1, False),
}


def prepare(folder, key, mode):
    name, size = key.split("-")
    n = int(size)
    d, r, reverse = CASES[name]
    test = f"std::int::mod x ({d})"
    test = f"0 == ({test})" if reverse else f"{test} == ({r})"
    source = f"""my count(x:int,n:int,total:int):int =
    if n == 0: total
    else if {test}: count(x+1,n-1,total+1)
    else: count(x+1,n-1,total)
my run size =
    my $s = 0
    for i in (-size)..<size: &s = $s + count(i,128,0)
    $s
say: run {n}
"""

    def remainder(x):
        mag = abs(x) % abs(d)
        return -mag if x < 0 else mag

    expected = sum(remainder(i + j) == r
                   for i in range(-n, n) for j in range(128))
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

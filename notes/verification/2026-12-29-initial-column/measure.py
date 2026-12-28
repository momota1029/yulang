"""First write, no write, and packed controls with precomputed readers."""
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

D = Path(__file__).resolve().parent
sys.path.insert(0, str(D.parent / "2026-12-29-column-scans"))
sys.path.insert(0, str(D.parent / "2026-12-29-stable-order"))
import balance
import ordering


def prepare(folder, key, mode):
    case, size = key.split("-")
    n = int(size)
    if case in ("arg", "positions"):
        return ordering.prepare(folder, case, n=n)
    assert case in ("deferred", "packed", "skipped")
    src = folder / f"{key}.yu"
    out = src.with_suffix(".out")
    values = r"(0..<n).map: \i -> i*i+3" if case == "packed" else "[..(3..<(n+3))]"
    start = "if i > 0: " if case == "skipped" else ""
    src.write_text(rf"""my fill(ids:list int, n:int) =
    my $out = {values}
    my saved = $out
    my $count = 0
    for i in 0..<n:
        &count = $count + 1
        {start}&out[i] = ids[i] + i
    my result:list int = $out
    (result, saved[0], saved[n-1], $count)
my ids = (0..<{n}).map: \i -> std::int::mod(i*733+19,{n})
say 0
my p = fill(ids, {n})
say 1
say p
""")
    result = [(i*733+19) % n + i for i in range(n)]
    if start:
        result[0] = 3
    last = (n-1)**2 + 3 if case == "packed" else n+2
    out.write_text(f"0\n1\n({result}, 3, {last}, {n})\n")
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

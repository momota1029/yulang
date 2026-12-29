"""Repeated calls over one shared list. Timing includes preparation and JIT."""
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

D = Path(__file__).resolve().parent
sys.path.insert(0, str(D.parent / "2026-12-29-column-scans"))
import balance


def prepare(folder, key, mode):
    name, size = key.split("-")
    n = int(size)
    count = 1024
    if name == "sum":
        head = """my scan(a, xs) = case xs:
    [] -> a
    [x, ..rest] -> scan(a+x,rest)
"""
        use = "scan(i,values)"
        answer = count*(count-1)//2 + count*n*(n+1)//2
    else:
        head = """my scan(key, i, xs) = case xs:
    [] -> 0
    [x, ..rest] -> if x == key: i else: scan(key,i+1,rest)
"""
        item = {"first": 1, "second": 2, "third": 3, "fourth": 4,
                "fifth": 5, "sixth": 6, "middle": 1+n//2, "last": n}[name]
        use = f"scan({item}, 1, values)"
        answer = count*item
    src = folder / f"{key}.yu"
    src.write_text(head + rf"""my values = (0..<{n}).map: \i -> i+1
my $a = 0
for i in 0..<{count}:
    &a += {use}
say $a
""")
    out = src.with_suffix(".out")
    out.write_text(f"{answer}\n")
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
            prepare(Path(sys.argv[2]), key, "all")
    elif len(sys.argv) == 2:
        balance.report(Path(sys.argv[1]))
    else:
        os.environ.update(YUAMI_CACHE="off", YULANG_CACHE="off")
        with TemporaryDirectory() as tmp:
            balance.measure(Path(tmp), list(map(Path, sys.argv[1:3])),
                            [("all", key) for key in sys.argv[3:]], prepare)

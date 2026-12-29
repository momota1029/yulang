"""A discarded unit at different positions in a counted traversal."""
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
    if case == "periodic":
        test = "builtin::int_mod i 7 == 3"
        matches = range(3, n, 7)
    else:
        first = {"first": 0, "half": n//2, "last": n-1, "never": n}[case]
        test = f"i == {first}"
        matches = range(first, first+1)
    src = folder / f"{key}.yu"
    out = src.with_suffix(".out")
    src.write_text(f"""my f(n:int) =
    my $out:array int = [..(0..<n)]
    my $value = -1
    for i in 0..<n:
        if {test}: &value = i
        &out[i] = $value
    ($out, $value)
say 0
my p = f {n}
say 1
say p
""")
    result = []
    value = -1
    for i in range(n):
        if i in matches:
            value = i
        result.append(value)
    out.write_text(f"0\n1\n({result}, {value})\n")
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

"""Time the calls, then compare every element of the resulting lists."""
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

D = Path(__file__).resolve().parent
sys.path.insert(0, str(D.parent / "2026-12-29-column-scans"))
import balance


def prepare(folder, key, mode):
    kind, count = key.split("-")
    n = int(count)
    code = (Path(os.environ["EXAMPLES"]) / "append.txt").read_text()
    code = code.removeprefix("use std::time::*\n")
    if code.count("builtin::length $xs") != 2:
        raise ValueError("unexpected list examples")
    code = code.replace("builtin::length $xs", "$xs")
    if kind == "fill":
        result = list(range(1, n + 1))
    elif kind == "fill_state":
        s, result = 42, []
        for _ in range(n):
            s = (s * 1103515245 + 12345) % 2147483648
            result.append(s)
    elif kind == "front":
        code += "\nmy front n =\n    my $xs = []\n    for i in 1..n: &xs = [i] + $xs\n    $xs\n"
        result = list(range(n, 0, -1))
    elif kind == "pair":
        code += "\nmy pair n =\n    my $xs = []\n    for i in 1..n: &xs = $xs + [i,i]\n    $xs\n"
        result = [i for i in range(1, n + 1) for _ in range(2)]
    else:
        raise ValueError(kind)
    path = folder / f"{key}.yu"
    path.write_text(code + f"\nsay 0\nmy xs = {kind} {n}\nsay 1\nsay xs\n")
    out = path.with_suffix(".out")
    out.write_text(f"0\n1\n{result}\n")
    return path, out


if __name__ == "__main__":
    if sys.argv[1] == "--inputs":
        for key in sys.argv[3:]:
            prepare(Path(sys.argv[2]), key, "prepared")
    else:
        balance.COUNT = int(sys.argv[1])
        if len(sys.argv) == 3:
            balance.report(Path(sys.argv[2]))
        else:
            os.environ.update(YUAMI_CACHE="off", YULANG_CACHE="off")
            with TemporaryDirectory() as tmp:
                balance.measure(Path(tmp), list(map(Path, sys.argv[2:4])),
                                [("prepared", k) for k in sys.argv[4:]], prepare)

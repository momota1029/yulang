"""Generate nested constant stores with an independent complete result."""
from math import isqrt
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
    if name == "sieve":
        src = (Path(os.environ["EXAMPLES"]) / "yu" / "sieve.yu").read_text()
        code = src.removeprefix("use std::time::*\n").split("my a0 =")[0]
        code += f"say: sieve {n}\n"
        alive = bytearray([1]) * (n + 1)
        for i in range(2, isqrt(n) + 1):
            if alive[i]:
                alive[i*i::i] = bytes(n//i - i + 1)
        expected = f"{sum(alive[2:])}\n"
    else:
        seq = list(range(n + 1))
        code = f"my $a = (0..{n}).map: \\i -> i\nsay 0\n"
        if name == "flat":
            code += f"for i in 0..<{n}: &a[i] = i+1\n"
            seq[:n] = range(1, n + 1)
        elif name == "empty":
            code += f"for i in 1..{n}:\n    for j in i..<i: &a[i*j] = i\n"
        else:
            stride = {"dense": 1, "stride": 7, "reverse": -3}[name]
            sign = 1 if stride > 0 else -1
            step = abs(stride)
            code += f"for i in 1..128:\n    for j in {min(0, sign*(n//step))}..{max(0, sign*(n//step))}: &a[j*({stride})] = i\n"
            seq[::step] = [128] * (1 + n//step)
        code += "say 1\nsay $a\n"
        expected = f"0\n1\n{seq}\n"
    src = folder / f"{key}.yu"
    src.write_text(code)
    out = src.with_suffix(".out")
    out.write_text(expected)
    return src, out


if __name__ == "__main__":
    balance.COUNT = 16
    if sys.argv[1] == "--inputs":
        for key in sys.argv[3:]:
            prepare(Path(sys.argv[2]), key, None)
    elif len(sys.argv) == 2:
        balance.report(Path(sys.argv[1]))
    else:
        os.environ.update(YUAMI_CACHE="off", YULANG_CACHE="off")
        with TemporaryDirectory() as tmp:
            tasks = [("all" if k.startswith("sieve-") else "prepared", k)
                     for k in sys.argv[3:]]
            balance.measure(Path(tmp), list(map(Path, sys.argv[1:3])), tasks, prepare)

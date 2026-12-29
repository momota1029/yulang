"""Isolate list processing in a supplied two-round sort."""
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

D = Path(__file__).resolve().parent
sys.path.insert(0, str(D.parent / "2026-12-29-column-scans"))
import balance


def prepare(folder, key, mode):
    original = (Path(os.environ["EXAMPLES"]) / "yu" / "msort.yu").read_text()
    code = original.removeprefix("use std::time::*\n").split("my a0 =")[0]
    op, size = key.split("-")
    n = int(size)
    mid = n // 2
    s, data = 42, []
    for _ in range(n):
        s = (s * 1103515245 + 12345) % 2147483648
        data.append(s)
    random = f"random({n}, 42, [])"
    if op == "generate":
        expr, result = random, data
    elif op == "split":
        code += f"my input = {random}\n"
        expr, result = f"split({mid}, input, [])", (data[:mid], data[mid:])
    elif op == "merge":
        code += f"my even = (0..<{n-mid}).map: \\i -> 2*i\n"
        code += f"my odd = (0..<{mid}).map: \\i -> 2*i+1\n"
        expr, result = "merge(even, odd, [])", list(range(n))
    elif op == "sort":
        code += f"my input = {random}\n"
        expr, result = f"msort({n}, input)", sorted(data)
    elif op == "all":
        expr, result = f"check: msort({n}, {random})", 0
        for x in sorted(data):
            result = (result*31 + x) % 1000003
    else:
        raise ValueError(key)
    src = folder / f"{key}.yu"
    src.write_text(code + f"say 0\nmy result = {expr}\nsay 1\nsay result\n")
    out = src.with_suffix(".out")
    out.write_text(f"0\n1\n{result}\n")
    return src, out

if __name__ == "__main__":
    balance.COUNT = 16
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

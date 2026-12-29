"""Use one fresh machine per execution of each clock-free input."""
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

D = Path(__file__).resolve().parent
sys.path.insert(0, str(D.parent / "2026-12-29-column-scans"))
import balance


def answer(name, n):
    total = 0
    if name == "collatz":
        for i in range(1, n + 1):
            while i != 1:
                total += 1
                i = 3 * i + 1 if i % 2 else i // 2
    elif name == "mandel":
        for row in range(n):
            for col in range(n):
                a, b = 3.0 * col / n - 2.0, 2.0 * row / n - 1.0
                x = y = 0.0
                for _ in range(50):
                    if x*x + y*y > 4.0:
                        break
                    total += 1
                    x, y = x*x - y*y + a, 2.0*x*y + b
    else:
        raise ValueError(name)
    return total


def prepare(folder, key, mode):
    name, count = key.split("-")
    path = Path(os.environ["EXAMPLES"]) / "yu" / (name + ".yu")
    body, split, _ = path.read_text().partition("my a0 = clock::now()")
    if not split:
        raise ValueError(path)
    src = folder / f"{key}.yu"
    src.write_text(body.removeprefix("use std::time::*\n")
                   + f"say: {name} {int(count)}\n")
    out = src.with_suffix(".out")
    out.write_text(f"{answer(name, int(count))}\n")
    return src, out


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

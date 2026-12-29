"""Check final states, both signs of the stride and ordinary fallback paths."""
from pathlib import Path
import os
import runpy
import sys
from tempfile import TemporaryDirectory

D = Path(__file__).resolve().parent
base = runpy.run_path(str(D.parent / "2026-12-29-scalar-transfer/responses.py"))
balance = base["balance"]


def source(name, n):
    if name in ("up", "down", "early"):
        body, _, _ = base["source"]("state", n)
        body = body.replace("v -> v\n", "v -> v+s\n")
        start = n if name == "down" else -n
        if name == "early":
            start = n + 1
        pred, step = ("<", -7) if name == "down" else (">", 3)
        body = body.replace("i == 0", f"i {pred} 0").replace("i-1", f"i{step:+d}")
        value = start
        while (value >= 0 if pred == "<" else value <= 0):
            value += step
        return body, f"state(countdown(), {start})", 2*value
    if name == "ticks":
        body, _, _ = base["source"]("read", n)
        body = body.replace("s+1", "s-5").replace("n == 0", "n < 2").replace("n-1", "n-3")
        count = 0
        index = n
        while index >= 2:
            count += 1
            index -= 3
        return body, f"run (loop {n}) 9", 2*(9-5*count)-5
    return base["source"](name, n)

def prepare(folder, key, mode):
    name, length = key.split("-")
    body, call, answer = source(name, int(length))
    path = folder / (key + ".yu")
    path.write_text(body + f"say 0\nmy answer = {call}\nsay 1\nsay answer\n")
    out = path.with_suffix(".out")
    out.write_text(f"0\n1\n{answer}\n")
    return path, out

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

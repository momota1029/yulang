"""Generate stand-alone, valid scripts. The caller never executes their instructions."""
from pathlib import Path
import sys

out = Path(sys.argv[1])
out.mkdir()


def emit(label, lines):
    path = out / (label + ".yu")
    with path.open("x", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")


def chain(depth):
    return ["my helper0 x = x + 1"] + [
        f"my helper{i} x = helper{i-1} x + 1" for i in range(1, depth)
    ]


def readers(n, helper, visibility="my"):
    return [f"{visibility} spare{i} x = {helper} x + {i}" for i in range(n)]


for n in [1, 8, 32, 128, 512]:
    for depth in [1, 8, 32]:
        end = f"helper{depth-1}"
        emit(f"shared{depth:02d}_{n:03d}",
             chain(depth) + readers(n, end) + [f"say: {end} 41"])
    emit(f"export_{n:03d}",
         chain(1) + readers(n, "helper0", "our") + ["say: helper0 41"])
    emit(f"unused_{n:03d}",
         chain(1) + [f"my spare{i} x = x + {i}" for i in range(n)] + ["say: helper0 41"])
    emit(f"used_{n:03d}",
         chain(1) + readers(n, "helper0") + [f"say: spare{i} 41" for i in range(n)])
    emit(f"cycle_{n:03d}", [
        "my positive x = if x < 1: 0 else: negative (x - 1)",
        "my negative x = if x < 1: 1 else: positive (x - 1)",
    ] + readers(n, "positive") + ["say: positive 4"])

for n in [1, 8, 32, 128]:
    pairs = []
    for i in range(n):
        pairs.extend([
            f"my left{i} x = if x < 1: helper0 x else: right{i} (x - 1)",
            f"my right{i} x = if x < 1: x + {i} else: left{i} (x - 1)",
        ])
    emit(f"back_{n:03d}", chain(1) + pairs + ["say: helper0 41"])

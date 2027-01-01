"""Reachable prefix and unreachable readers in different declaration orders."""
import sys
from pathlib import Path

out = Path(sys.argv[1])
out.mkdir()
for n in (1, 8, 32, 48):
    helpers = ["my helper0 x = x+1"] + [
        f"my helper{i} x = helper{i-1} x + 1" for i in range(1, n)
    ]
    call = f"helper{n-1}"
    unused = [f"my unused x = {call} x"]
    for family, lines in [
        ("reverse", unused + helpers + [f"say: {call} 0"]),
        ("middle", ["my early x = x+2", "say: early 3"] + helpers + unused + [f"say: {call} 0"]),
        ("mixed", helpers + ["my spare x = x+1"] + unused + [f"say: {call} 0"]),
        ("structures", ["struct sample {v:int}"] + helpers + unused + [f"say: {call} 0"]),
    ]:
        (out/f"{family}{n:03}.yu").write_text("\n".join(lines)+"\n")

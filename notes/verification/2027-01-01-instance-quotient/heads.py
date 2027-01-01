"""Calls across source-order initialization, including ordinary fallback paths."""
from itertools import product
from pathlib import Path
import sys

out = Path(sys.argv[1])
out.mkdir()
bodies = [
    "wrap x = previous x",
    "wrap x = previous: x+1",
    "wrap x = previous(x)",
    "wrap x = previous (x+seed)",
    "wrap x = previous (if x < 0: x else: seed)",
    "wrap x = previous {say 8; x}",
    "wrap x = previous (previous x)",
    "wrap x = (previous x)+1",
    "wrap x = (previous x, seed)",
    "wrap (x:int) = previous x",
    "wrap previous = previous 5",
    "wrap x = previous unknown",
]
for i, (depth, binder, template, actual) in enumerate(product(
    (0, 1, 5, 12), ("my", "our"), bodies, ("9", '"bad"', "(\\n -> n+1)")
)):
    lines = ['my seed = {say 4; 1+2}', "my f0 x = seed+x"]
    for k in range(depth):
        lines.append(f"my f{k+1} x = f{k} x")
    lines.append(f"{binder} " + template.replace("previous", f"f{depth}"))
    lines.append("say: wrap " + actual)
    (out / f"heads{i:04}.yu").write_text("\n".join(lines) + "\n")

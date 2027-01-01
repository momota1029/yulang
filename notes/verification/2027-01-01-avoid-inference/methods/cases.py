"""Vary receivers, their names and the number of actual selections."""
import sys
from pathlib import Path

out = Path(sys.argv[1])
out.mkdir()
for n in [1, 8, 32, 128, 512]:
    defs = ["struct box { v: int } with:"]
    defs.extend(f"    our x.pick{i} = x.v+{i}" for i in range(n))
    for suffix, roots in [
        ("one", ["say: (box {v:1}).pick0"]),
        ("all", [f"say: (box {{v:1}}).pick{i}" for i in range(n)]),
        ("list", ["say: ["+",".join(f"(box {{v:1}}).pick{i}" for i in range(n))+"]"]),
        ("body", ["my read (x:box) = x.pick0", "say: read (box {v:1})"]),
    ]:
        (out / f"{suffix}{n:03}.yu").write_text("\n".join(defs + roots) + "\n")
    types = [f"struct owner{i} {{v:int}} with:\n    our x.pick = x.v+{i}" for i in range(n)]
    (out / f"owners{n:03}.yu").write_text("\n".join(types + ["say: (owner0 {v:1}).pick"]) + "\n")

"""Successful call chains for work counts. Keep execution cases small."""

import sys
from pathlib import Path

out = Path(sys.argv[1])
out.mkdir(exist_ok=True)

for depth in (2, 4, 6, 8, 10, 12):
    source = "my f0 x = (x.0,x.1 + 1)\n"
    for i in range(depth):
        source += f"my f{i + 1} x = f{i} (f{i} x)\n"
    (out / f"mixed{depth:02}.yu").write_text(source + f"say: f{depth} (1,2+3)\n")

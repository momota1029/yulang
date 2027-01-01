"""Vary tuple width and application depth independently."""
import sys
from pathlib import Path

out = Path(sys.argv[1])
out.mkdir(exist_ok=True)
for width in (2, 4, 8, 16, 32):
    fields = ",".join(f"x{i}" for i in range(width))
    values = ",".join(str(i + 1) for i in range(width))
    for depth in (0, 1, 2, 4, 8, 16):
        rhs = "hop (" * depth + "t" + ")" * depth
        code = (
            "our hop x = x\n"
            f"our route t = {{my ({fields}) = {rhs}; x0}}\n"
            f"say: route ({values})\n"
        )
        (out / f"route{width:02}-{depth:02}.yu").write_text(code, encoding="utf-8")

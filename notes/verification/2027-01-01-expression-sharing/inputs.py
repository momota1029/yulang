"""Generate successful, tiny-result programs for checking with the standard Prelude."""
from pathlib import Path
import sys

out = Path(sys.argv[1])
out.mkdir()
wide = ",".join(map(str, range(72)))
for depth in (2, 4, 6, 8, 10):
    for family in ("wide", "duplicate", "narrow"):
        lines = ["my f0 x = x"]
        for i in range(depth):
            rhs = f"f{i} (f{i} x)"
            if family == "duplicate":
                rhs = f"(f{i} x,f{i} x)"
            lines.append(f"my f{i + 1} x = {rhs}")
        if family == "duplicate":
            lines.append(f"say: (f{depth} 1)" + ".0" * depth)
        else:
            arg = wide if family == "wide" else "1,2"
            lines.append(f"say: (f{depth} ({arg})).0")
        (out / f"{family}{depth:02}.yu").write_text("\n".join(lines) + "\n")

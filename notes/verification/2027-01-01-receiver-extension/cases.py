"""Reopen a polymorphic identity between method results and later receivers."""
from pathlib import Path
import sys

out = Path(sys.argv[1])
out.mkdir(exist_ok=True)
for n in [1, 4, 8, 16, 32, 64]:
    for name, ty, arg, method, suffix in [
        ("string", "str", '" a "', "trim", ".len"),
        ("float", "float", "16.0", "sqrt", ""),
    ]:
        lines = ["my id x = x", f"my f (x:{ty}) ="]
        expr = "x"
        for i in range(n):
            lines.append(f"    my y{i} = id ({expr}.{method})")
            expr = f"y{i}"
        lines += [f"    {expr}{suffix}", f"say: (f {arg}, id true)"]
        (out / f"{name}{n:03}.yu").write_text("\n".join(lines) + "\n")
    fields = ", ".join(["(id y).len"] * n)
    (out / f"fan{n:03}.yu").write_text(
        f'my id x = x\nmy f (x:str) =\n    my y = x.trim\n    ({fields})\nsay: f " a "\n'
    )

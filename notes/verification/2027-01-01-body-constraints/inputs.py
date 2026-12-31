"""Vary the depth of repeated scalar and mixed-product applications."""
from pathlib import Path
import sys

out = Path(sys.argv[1])
out.mkdir()
for depth in (2, 4, 6, 8, 10):
    for stem, body, seed in (
        ("trim", "builtin::str_trim x", '" hello "'),
        ("nested", "builtin::str_trim (builtin::str_trim x)", '" hello "'),
        ("mod", "builtin::int_mod x 17", "99"),
        ("arithmetic", "x+1", "7"),
        ("product", "(builtin::int_mod x.0 17, x.1)", "(99,7)"),
    ):
        lines = [f"my f0 x = {body}"]
        for i in range(depth):
            lines.append(f"my f{i + 1} x = f{i} (f{i} x)")
        lines.append(f"say: f{depth} {seed}")
        (out / f"{stem}{depth:02}.yu").write_text("\n".join(lines) + "\n")

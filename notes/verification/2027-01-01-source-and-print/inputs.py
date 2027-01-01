"""Small and large manuscripts, a partial edit, and ordinary programs."""
from pathlib import Path
from runpy import run_path
import sys

root = Path(sys.argv[1])
root.mkdir()
v = Path(__file__).resolve().parents[1]
run_path(str(v / "2026-12-30-typesetting-costs/pages.py"))["sources"](root)
prefix = (root / "short/article.yu").read_text().split("Row 001")[0]
for name, body in (
    ("japanese", ((v / "yumark-japanese.yum").read_text() + "\n\n") * 60),
    ("latin", (root / "long/article.yu").read_text()[len(prefix):]),
    ("formulas", (root / "math/article.yu").read_text()[len(prefix):] * 12),
):
    (root / (name + ".yu")).write_text(prefix + body)
(root / "draft.yu").write_text((root / "japanese.yu").read_text() + "未完の式 $sqrt((1+")
(root / "bindings.yu").write_text("".join(f"my x{i} = ({i} + 5) * 3\n" for i in range(1500)))
(root / "partial.yu").write_text((root / "bindings.yu").read_text().replace("x42 = (42 + 5)", "x42 = (42 + 5"))

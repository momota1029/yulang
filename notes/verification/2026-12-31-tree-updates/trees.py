"""Reuse the same batch lengths and pair order for the two comparisons."""
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "2026-12-30-map-and-text"))
import paired

d = Path(sys.argv[1]).resolve()
previous = sys.argv[2] == "previous"
paired.engines = ("prior", "base") if previous else ("base", "jit")
names = ("build", "bst", "walks")
count = len(names) if previous else 14

if d.is_dir():
    root = d
    if previous:
        root = d / "previous"
        (root / "cases").mkdir(parents=True)
        for name in names:
            for ext in (".yu", ".out"):
                path = Path("cases") / (name + ext)
                (root / path).symlink_to(d / path)
        for tag in paired.engines:
            (root / ("run-" + tag)).symlink_to(d / ("run-" + tag))
    paired.measure(root, count)
else:
    paired.report(d, count)

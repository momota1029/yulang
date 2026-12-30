"""Measure the final entry check with the same four processes per session."""
import csv
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "2026-12-30-map-and-text"))
import paired

root = Path(sys.argv[1]).resolve()
dest = root / "combined"
cases = dest / "cases"
if len(sys.argv) == 3:
    paired.report(Path(sys.argv[2]), len(list(cases.glob("*.out"))))
    sys.exit()

cases.mkdir(parents=True)
for tag in paired.engines:
    name = "run-" + tag
    (dest / name).symlink_to(root / "end" / name)
for origin in (root, root / "sizes", root / "short"):
    for src in (origin / "cases").iterdir():
        (cases / src.name).symlink_to(src.resolve())
count = 39
if (root / "control").is_dir():
    with (here.parent / "2026-12-30-ssa/daily.csv").open() as f:
        expected = {r["case"]: r["result"] for r in csv.DictReader(f) if r["engine"] == "base"}
    for src in (root / "control").glob("*.yu"):
        (cases / ("daily-" + src.name)).symlink_to(src.resolve())
        (cases / ("daily-" + src.stem + ".out")).write_text(expected[src.stem] + "\n")
    count += 16
paired.measure(dest, count)

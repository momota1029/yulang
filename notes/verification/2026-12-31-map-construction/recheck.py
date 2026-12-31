"""One alternating session for two possible regressions and one pair workload."""
import csv
from pathlib import Path
from statistics import median
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "2026-12-30-map-and-text"))
import paired

paired.engines = ("base", "compact", "jit")
paired.sessions = 1
path = Path(sys.argv[1]).resolve()
if path.is_dir():
    paired.measure(path, 3)
else:
    with path.open() as f:
        rows = list(csv.DictReader(f))
    assert len(rows) == 54
    print("case version median_ms new_over_base min_ratio max_ratio")
    for name in ("indexed", "literal", "log"):
        for engine in paired.engines:
            items = [r for r in rows if r["case"] == name and r["engine"] == engine]
            assert [int(r["pair"]) for r in items] == list(range(6))
            values = [float(r["wall_ns"]) / 1e6 for r in items]
            if engine == "base":
                base = values
            ratios = [x / y for x, y in zip(values, base)]
            print(name, engine, round(median(values), 6),
                  *(round(f(ratios), 6) for f in (median, min, max)))

"""Summarize the paired exports. Row zero includes the initial cache fill."""
from pathlib import Path
import json
from statistics import median
import sys


def report(path):
    rows = list(map(json.loads, path.read_text().splitlines()))
    assert len(rows) == 24
    for name, count in (("curves", 3), ("scenes", 7)):
        series = [r for r in rows if r["name"] == name]
        assert len(set((r["bytes"], r["sha256"]) for r in series)) == 1
        print(name, series[0]["bytes"], series[0]["sha256"])
        old, new = [[r for r in series if r["version"] == v] for v in ("before", "after")]
        for side in old, new:
            assert [r["sample"] for r in side] == list(range(count + 1))
            assert [r["reused"] for r in side] == [0] + [8 if name == "scenes" else 0] * count
        for field in "ms", "cpu_ms", "pages", "video", "mux":
            a, b = [[(r if field in r else r["stages"])[field] for r in side[1:]]
                    for side in (old, new)]
            span = lambda x: f"{median(x):.2f} ({min(x):.2f}–{max(x):.2f})"
            change = (median(b) / median(a) - 1) * 100
            print(field, span(a), span(b), f"{change:+.2f}%", sum(x > y for x, y in zip(a, b)), count)


if __name__ == "__main__":
    report(Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("exports.jsonl"))

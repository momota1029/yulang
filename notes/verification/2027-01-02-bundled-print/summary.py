"""Check routes, PDF identities and trial counts before displaying medians."""
from collections import defaultdict
import csv
from pathlib import Path
from statistics import median
import sys

out = Path(sys.argv[1])
hashes = {}
with (out / "calls.csv").open() as stream:
    rows = list(csv.DictReader(stream))
assert len({(r["case"], r["header"], r["version"]) for r in rows}) == len(rows) == 12
for r in rows:
    plain = r["version"] == "plain"
    miss = plain or (r["version"] == "before" and r["header"] == "spaced")
    counts = [int(r[key]) for key in ("link", "compile", "decode", "bind")]
    expected = [1, 1, 0, 0] if miss else [2 if r["version"] == "before" else 0, 0, 1, 1]
    assert counts == expected and bool(int(r["cache_bytes"])) == miss, r
    assert hashes.setdefault(r["case"], r["pdf_sha256"]) == r["pdf_sha256"]
for name, expected in [("primary", 14), ("secondary", 10), ("repeat", 6)]:
    data = out / (name + ".csv")
    if name != "primary" and not data.exists():
        continue
    series = defaultdict(list)
    with data.open() as stream:
        for r in csv.DictReader(stream):
            if r["version"] not in ("typst", "pdflatex"):
                assert hashes[r["case"]] == r["pdf_sha256"]
            series[r["case"], r["header"], r["version"]].append(r)
    assert len(series) == expected
    print(name, "median [min, max] ms / CPU ms / RSS MiB")
    for key, group in sorted(series.items()):
        assert [r["trial"] for r in group] == list("012345" if name == "repeat" else "0123")
        wall = [int(r["wall_ns"])/1e6 for r in group[1:]]
        cpu = [int(r["cpu_ns"])/1e6 for r in group[1:]]
        rss = [int(r["rss_kib"])/1024 for r in group[1:]]
        print(*key, f"{median(wall):.2f} [{min(wall):.2f}, {max(wall):.2f}]",
              f"/ {median(cpu):.2f} / {median(rss):.1f}")

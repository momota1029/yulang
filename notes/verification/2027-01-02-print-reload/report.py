"""Check the two outputs and summarize paired trials. Times in ms, RSS in MiB."""
from collections import defaultdict
import csv
from pathlib import Path
from statistics import median
import sys

root = Path(sys.argv[1])
hashes = {}
for filename, count, metrics in [
    ("intervals.csv", 5, ("inflate_ns", "columns_ns", "load_ns", "link_ns",
                          "check_ns", "prepare_ns", "total_ns", "execute_ns")),
    ("wall.csv", 7, ("wall_ns", "cpu_ns", "rss_kib")),
]:
    print(filename)
    values = defaultdict(lambda: defaultdict(dict))
    with (root / filename).open() as f:
        for row in csv.DictReader(f):
            case, version, trial = row["case"], row["version"], int(row["trial"])
            if version != "typst":
                assert hashes.setdefault(case, row["pdf_sha256"]) == row["pdf_sha256"]
                assert int(row.get("cache_bytes", "0")) == 0
            if trial == 0:
                continue
            for key in metrics:
                seq = values[case, key][version]
                assert trial not in seq
                seq[trial] = int(row[key]) / (1024 if key == "rss_kib" else 1e6)
    for (case, metric), group in values.items():
        assert all(set(seq) == set(range(1, count + 1)) for seq in group.values())
        before, after = group["before"], group["after"]
        delta = [100 * (1 - after[i]/before[i]) for i in before]
        def interval(seq):
            v = seq.values()
            return f"{median(v):.2f} [{min(v):.2f}, {max(v):.2f}]"
        print(case, metric, interval(before), interval(after),
              f"{median(delta):+.1f}%", f"{sum(d > 0 for d in delta)}/{count}",
              interval(group["typst"]) if "typst" in group else "")

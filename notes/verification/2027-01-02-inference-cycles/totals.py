"""Check the return counts for each walk batch and sum each pass separately."""
import csv
from pathlib import Path
import sys

rows = list(csv.DictReader(Path(sys.argv[1]).open()))
first, second = rows[:43], rows[43:]
assert len(rows) == 86
assert [r["file"] for r in first] == [r["file"] for r in second]
keys = """checks starts visited no_descent probes nonfree terminal skip_done
descents deep_path cycle finish output fields single pair triple four_plus
total_length to_end to_output to_fields""".split()


def collect(group, repeat):
    totals = dict.fromkeys(keys, 0)
    for row in group:
        assert int(row["pass"]) == repeat
        d = {k: int(row[k]) for k in keys}
        assert d["visited"] == d["starts"] + d["descents"]
        assert d["descents"] == d["finish"] + d["output"] + d["fields"]
        assert d["single"] + d["pair"] + d["triple"] + d["four_plus"] == (
            d["to_end"] + d["to_output"] + d["to_fields"])
        assert d["finish"] == d["total_length"]
        assert d["finish"] >= d["single"] + 2*d["pair"] + 3*d["triple"] + 4*d["four_plus"]
        for k in keys:
            totals[k] += d[k]
    return totals


a, b = collect(first, 0), collect(second, 1)
out = csv.writer(sys.stdout, lineterminator="\n")
out.writerow(["event", "first_check", "second_check"])
for key in keys:
    out.writerow([key, a[key], b[key]])

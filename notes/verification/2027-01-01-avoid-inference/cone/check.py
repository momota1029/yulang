"""Validate and group the paired walk counters. First three are the large examples."""
import csv
import sys
from pathlib import Path

with Path(sys.argv[1]).open() as f:
    data = csv.DictReader(f)
    rows = list(data)
    names = data.fieldnames[1:]
assert len(rows) == len({row["case"] for row in rows}) == 43
assert [row["case"] for row in rows[:3]] == ["stationarity", "regression", "pcatools"]
for row in rows:
    for key in names:
        row[key] = int(row[key])
        assert row[key] >= 0
    assert row["checks"] == row["equal"] >= row["reject"]
    assert row["seedless"] <= row["checks"]
    assert row["slots"] >= row["live"] >= row["eligible"] >= row["candidates"]
    assert row["initial"] + row["added"] == row["seeds"] <= row["live"]
    assert row["old_done"] <= row["old_first"] <= row["eligible"]
    assert row["new_done"] <= row["new_first"] <= row["eligible"]
    assert row["new_starts"] <= row["candidates"] <= row["seeds"]
    assert row["old_starts"] <= row["old_first"]
    assert row["new_starts"] <= row["new_first"]
    if not row["reject"]:
        assert row["old_first"] == row["eligible"]
        assert row["candidates"] <= row["new_first"]
        assert row["new_children"] <= row["old_children"]
assert sum(row["checks"] for row in rows) > 0
# The previous work.py survey used its own instrumentation on this same revision.
ref = Path(sys.argv[2]) if len(sys.argv) > 2 else Path(__file__).resolve().parents[1]/"final.csv"
if len(sys.argv) > 2 or ref.is_file():
    with ref.open() as f:
        expected = [(r["case"], int(r["events"]), int(r["units"])) for r in
                    csv.DictReader(f) if r["stage"] == "cycle_slots"]
    observed = [(r["case"], r["checks"], r["slots"]) for r in rows]
    assert observed == expected, "mismatch against cycle_slots in " + str(ref)
w = csv.writer(sys.stdout, lineterminator="\n")
w.writerow(["group", *names])
for label, group in [("all43",rows), ("large3",rows[:3]), ("rest40",rows[3:]),
                     ("numbered23",rows[3:26]), ("tools4",rows[26:30]), ("generated13",rows[30:])]:
    w.writerow([label, *(sum(r[k] for r in group) for k in names)])

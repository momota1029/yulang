"""Account for changes by file, including all failed substitution attempts."""
import csv
import sys
from pathlib import Path


def read(path):
    data = {}
    with path.open() as file:
        for row in csv.DictReader(file):
            stages = data.setdefault(row["case"], {})
            assert row["stage"] not in stages
            stages[row["stage"]] = int(row["events"]), int(row["units"])
    return data


root = Path(sys.argv[1])
a, b = (read(root / f"{s}.csv") for s in ["control", "final"])
assert len(a) == 43 and a.keys() == b.keys()
for name, old in a.items():
    new = b[name]
    removed = old["ports"][0] - new["ports"][0]
    _, calls = new["substituted"]
    assert calls == old["open"][0] - new["open"][0], name
    assert calls == old["span"][0] - new["span"][0], name
    assert removed == old["open"][1] - new["open"][1], name
    assert old["snapshots"] == new["snapshots"], name
    assert old["interpreter"] == new["interpreter"], name
    if calls:
        print(name, calls, "substituted,", removed, "ports removed")
for stage in ["body_attempt", "closed_attempt", "substituted", "immediate"]:
    counts = [case[stage] for case in b.values()]
    events, units = zip(*counts)
    print(stage, sum(x > 0 for x in events), "files,", sum(events), "events,", sum(units), "units")

left, right = (read(root / f"forward-{s}.csv") for s in ["control", "final"])
assert left.keys() == right.keys() and len(left) == 7
for name in sorted(left):
    n = int(name.removeprefix("forward"))
    assert left[name]["ports"][0] == 20 + 2 * n
    assert right[name]["ports"][0] == 18
    assert right[name]["substituted"][1] == n + 2
    print(name, left[name]["ports"][0], right[name]["ports"][0])

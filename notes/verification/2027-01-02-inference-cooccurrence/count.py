"""Count events separately for each input. The last four inputs are controls."""
import csv
import sys
from collections import Counter
from pathlib import Path


events = ("publish", "open", "symbolic")
reasons = ("metadata", "layout", "lower", "caps", "candidate")
columns = (
    "events schemes ports multiple shared shared_schemes shared_ports "
    "shared_guard shared_guard_schemes shared_guard_ports shared_guard_dispatch shared_guard_demand "
    "flat joined joined_schemes "
    "joined_ports metadata layout lower caps candidate"
).split()
cases = {}
case = None
for line in Path(sys.argv[1]).read_text().splitlines():
    if line.startswith("CASE "):
        assert case is None
        case = line.split()[1]
        assert case not in cases
        cases[case] = {e: [] for e in events}
    elif line == "END":
        assert case is not None
        case = None
    elif case is not None:
        tag, event, scheme, ports, stage, *flags = line.split()
        assert tag == "Y" and stage in ("other", "flat", *reasons)
        cases[case][event].append((scheme, int(ports), stage, *map(int, flags)))

assert case is None and len(cases) == 47
assert list(cases)[43:] == ["choose", "identity", "together", "apart"]


def count(rows):
    data = Counter()
    seen, shared_ids, guarded_ids, joined_ids = set(), set(), set(), set()
    for key, ports, stage, multiple, shared, guard, dispatch, demand in rows:
        seen.add(key)
        data["events"] += 1
        data["ports"] += ports
        data["multiple"] += multiple
        data["flat"] += stage != "other"
        if shared:
            assert multiple
            shared_ids.add(key)
            data["shared"] += 1
            data["shared_ports"] += ports
            if guard:
                guarded_ids.add(key)
                data["shared_guard"] += 1
                data["shared_guard_ports"] += ports
                data["shared_guard_dispatch"] += dispatch
                data["shared_guard_demand"] += demand
        if stage in reasons:
            assert multiple
            joined_ids.add(key)
            data["joined"] += 1
            data["joined_ports"] += ports
            data[stage] += 1
        if stage == "candidate":
            assert shared
    data.update(
        schemes=len(seen), shared_schemes=len(shared_ids),
        shared_guard_schemes=len(guarded_ids), joined_schemes=len(joined_ids),
    )
    return data


assert count(cases["choose"]["publish"])["candidate"] == 1
assert count(cases["choose"]["symbolic"])["candidate"] == 2
assert count(cases["identity"]["publish"])["multiple"] == 0
for event in ("publish", "open"):
    assert count(cases["together"][event])["shared"] == 1
    assert count(cases["apart"][event])["multiple"] == 1
    assert count(cases["apart"][event])["shared"] == 0

out = csv.writer(sys.stdout, lineterminator="\n")
out.writerow(["case", "event", *columns])
total = {e: Counter() for e in events}
for i, (name, batch) in enumerate(cases.items()):
    for event in events:
        row = count(batch[event])
        if i < 43:
            total[event].update(row)
        out.writerow([name, event, *(row[c] for c in columns)])
for event in events:
    out.writerow(["total43", event, *(total[event][c] for c in columns)])

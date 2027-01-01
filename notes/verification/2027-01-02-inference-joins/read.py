"""Compare the order buffers and count join opportunities in the same openings."""
from ast import literal_eval
from collections import Counter, defaultdict
import csv
from pathlib import Path
import sys

before, after, out = map(Path, sys.argv[1:])
out.mkdir()
columns = ("open guarded linked two_by_one two_by_two rectangles fewer_edges "
           "solves multi unique unique_slots written grouped read").split()
details = Counter()


def inspect_opening(lines, event, name, counts):
    counts["open"] += 1
    site = int(lines[0].split()[2])
    links = set()
    groups = []
    outputs = defaultdict(list)
    for line in lines[1:]:
        if line.startswith("J output "):
            src, dst, width, flow = map(int, line.split()[2:])
            if flow and width > 1:
                outputs[dst].append((src, width))
        elif line.startswith("J values "):
            values = dict(literal_eval(line[len("J values "):]))
        elif line.startswith("J links "):
            links = set(literal_eval("[" + line.split(" [", 2)[1]))
        elif line.startswith("J group "):
            keys, slots = line[len("J group "):].split("] [")
            groups.append((literal_eval(keys + "]"), literal_eval("[" + slots)))

    # One hypothetical private relay per identical ordered list within this call.
    for sources, m in Counter(map(tuple, outputs.values())).items():
        k = len(sources)
        if len({i for i, _ in sources}) == k and k * m > k + m:
            counts["rectangles"] += 1
            counts["fewer_edges"] += k * m - k - m

    if event[6:8] != ["1", "1"]:
        assert not groups
        return
    counts["guarded"] += 1
    assert len(groups) == 1  # true for this corpus, never take just the first
    keys, slots = groups[0]
    ports = {values[i] for i in keys}
    assert len(ports) == len(keys)
    assert all(((values[i], i) in links) == bool(site) for i in keys)
    counts["linked"] += site
    common = [dst for dst, sources in outputs.items() if ports <= {i for i, _ in sources}]
    assert len(common) == len(slots)
    if len(keys) == 2:
        counts["two_by_one"] += len(common) == 1
        counts["two_by_two"] += len(common) == 2
    details[name, event[2], tuple(keys), tuple(slots), site, int(event[3])] += 1


def read(path):
    cases = {}
    name = None
    stack = []
    for line in path.read_text().splitlines():
        if line.startswith("CASE "):
            name = line.split()[1]
            assert name not in cases
            cases[name] = counts = Counter()
        elif line == "END":
            assert not stack
            name = None
        elif name and line.startswith("J order "):
            n, repeated, written = map(int, line.split()[2:])
            counts["solves"] += 1
            counts["multi"] += n > 1
            counts["unique"] += n > 1 and not repeated
            counts["unique_slots"] += written if not repeated else 0
            counts["written"] += written
        elif name and line.startswith("J use "):
            counts["grouped"] += 1
            counts["read"] += int(line.split()[2])
        elif name and line.startswith("J begin "):
            stack.append([line])
        elif name and line.startswith("Y open "):
            inspect_opening(stack.pop(), line.split(), name, counts)
        elif stack and line.startswith("J "):
            stack[-1].append(line)
    assert name is None and len(cases) == 48
    assert list(cases)[43:] == ["choose", "identity", "together", "apart", "wide"]
    assert cases["wide"]["fewer_edges"] == 6
    assert cases["together"]["two_by_two"] == 1 and not cases["apart"]["guarded"]
    cases["total43"] = sum(list(cases.values())[:43], Counter())
    return cases


old = read(before)
with (out / "groups.csv").open("w") as f:
    table = csv.writer(f, lineterminator="\n")
    ids = defaultdict(dict)
    table.writerow(["case", "scheme", "keys", "slots", "linked", "ports_per_open", "calls"])
    for (name, key, keys, slots, site, ports), calls in details.items():
        number = ids[name].setdefault(key, len(ids[name]) + 1)
        table.writerow([name, number, " ".join(map(str, keys)), " ".join(map(str, slots)), site, ports, calls])
details.clear()
new = read(after)
with (out / "work.csv").open("w") as f:
    table = csv.writer(f, lineterminator="\n")
    table.writerow(["case", *columns, "new_written", "new_read"])
    for name, row in old.items():
        for key in columns:
            if key not in ("unique_slots", "written", "read"):
                assert row[key] == new[name][key]
        assert not new[name]["unique_slots"]
        table.writerow([name, *(row[c] for c in columns), new[name]["written"], new[name]["read"]])

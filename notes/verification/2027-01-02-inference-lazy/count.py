"""Summarize FIELD occurrences. Count a kind of observation at most once per occurrence."""
import collections
import sys

info = {}
events = collections.defaultdict(set)
groups = collections.defaultdict(list)
case = None
roots = collections.defaultdict(list)
rest = []
for line in sys.stdin:
    if line.startswith("CASE "):
        _, run, case = line.split()
    elif line.startswith("TYPE "):
        _, tag, role, center, direct = line.split()
        assert tag != "0" and tag not in info
        info[tag] = role, center, direct
    elif line.startswith("TOUCH "):
        _, tag, mode, loc = line.split()
        events[tag].add((mode, loc.split("/rows/")[-1]))
    elif line.startswith("FIELD ") and int(case) < 43:
        _, tag, selected, name = line.split(maxsplit=3)
        role, center, direct = info[tag]
        groups[run, selected, role].append(tag)
        if selected == "0":
            rest.append(tag)
    elif line.startswith("REST ") and int(case) < 43:
        assert len(rest) == int(line.split()[2])
        roots[run].append(rest)
        rest = []
assert not rest

labels = ("fields unique direct_shape has_center center_write center_flow center_project "
          "repr positive scalar more_read write project flow_from flow_to spread center list only_scans none")
reads = {"graph/representations.rs:137": "repr", "graph/bound_support.rs:82": "positive",
         "graph/project.rs:1278": "scalar"}

def modes_of(tag):
    return {reads.get(loc, "more_read") if mode == "read" else mode for mode, loc in events[tag]}


if sys.argv[1:] == ["--roots"]:
    print("pass,roots,any_scan_only_constant,all_scan_only_constant,all_count,lists,only_sequence_write")
    for run, records in sorted(roots.items()):
        candidates = [[info[t][0] == "constant" and bool(modes_of(t)) and
                       modes_of(t) <= {"repr", "positive"} for t in tags] for tags in records]
        lists = groups[run, "0", "list"]
        seq = sum({loc for mode, loc in events[t] if mode == "write"} ==
                  {"graph/arrays/heads.rs:298"} for t in lists)
        print(run, len(records), sum(map(any, candidates)), sum(map(all, candidates)),
              sum(len(row) for row in candidates if all(row)), len(lists), seq, sep=",")
    sys.exit(0)

print("pass,selected,role," + ",".join(labels.split()))
for (run, selected, role), tags in sorted(groups.items()):
    counts = collections.Counter(fields=len(tags), unique=len(set(tags)))
    for tag in tags:
        _, center, direct = info[tag]
        modes = modes_of(tag)
        if not modes:
            counts["none"] += 1
        elif modes <= {"repr", "positive"}:
            counts["only_scans"] += 1
        counts.update(modes)
        counts["direct_shape"] += direct == "true"
        if center != "0":
            counts["has_center"] += 1
            seen = {mode for mode, _ in events[center]}
            counts["center_write"] += "write" in seen
            counts["center_flow"] += bool({"flow_from", "flow_to"} & seen)
            counts["center_project"] += "project" in seen
    assert set(counts) <= set(labels.split())
    print(run, selected, role, *(counts[k] for k in labels.split()), sep=",")

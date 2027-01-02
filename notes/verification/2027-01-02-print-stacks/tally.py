"""Check that both manuscripts follow the same expansion sequence."""
import csv
import hashlib
from collections import defaultdict, Counter
from pathlib import Path
import sys

d, out = map(Path, sys.argv[1:])
trace = (d/"math.trace").read_bytes()
assert trace == (d/"paper.trace").read_bytes()
sources = defaultdict(list)
for path in Path("lib").rglob("*.yu"):
    sources[path.stat().st_size].append(path)
data = {}
calls = Counter()
counts = defaultdict(Counter)
stack = []
peak = 0
for record in trace.decode().splitlines():
    # trace.py emits literal backslash-t separators.
    what, *fields = record.split(r"\t")
    if what == "start":
        size, begin, body, end, site, steps = map(int, fields[1:])
        path, = sources[size]
        if size not in data:
            data[size] = path.read_bytes()
        text = data[size]
        assert 0 <= begin <= body <= end <= size
        line = text[:begin].count(b"\n") + 1
        signature = " ".join(text[begin:body].decode().split())
        key = (str(path), line, body, signature[:100])
        parent = stack[-1][0] if stack else None
        calls[parent, key, site] += 1
        stack.append([key, steps, 0, None])
        peak = max(peak, len(stack))
    elif what in ("reuse", "body", "abstract"):
        assert stack and stack[-1][-1] is None
        stack[-1][-1] = what
    else:
        assert what == "end"
        key, start, children, action = stack.pop()
        assert action is not None
        counts[key][action] += 1
        counts[key]["requests"] += 1
        delta = int(fields[0])-start
        counts[key]["net"] += delta-children
        if stack:
            stack[-1][2] += delta
assert not stack
total = Counter()
for row in counts.values():
    total.update(row)
print("identical", hashlib.sha256(trace).hexdigest(), "max depth", peak, len(counts), total)
with (out/"expansions.csv").open("w") as f:
    w = csv.writer(f, lineterminator="\n")
    keys = ["requests","body","reuse","abstract","net"]
    w.writerow(["path","line","start","declaration",*keys])
    for key, row in sorted(counts.items(), key=lambda x: -x[1]["body"]):
        w.writerow([*key, *(row[k] for k in keys)])
with (out/"sites.csv").open("w") as f:
    w = csv.writer(f, lineterminator="\n")
    w.writerow(["parent","callee","site","requests"])
    label = lambda key: f"{key[0]}:{key[1]}" if key else "root"
    for (parent, key, site), n in calls.most_common(50):
        w.writerow([label(parent), label(key), site, n])
by_file = defaultdict(Counter)
for (path, *_), row in counts.items():
    by_file[path].update(row)
for path, row in sorted(by_file.items()):
    print(path, row)

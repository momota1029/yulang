"""Port changes after taking a snapshot, by individual ID and by array."""
import collections
import sys

data = collections.defaultdict(lambda: [[0] * 8 for _ in range(3)])
key = None
for line in sys.stdin:
    if line.startswith("CASE "):
        _, run, i = line.split()
        key = (int(run), "corpus" if int(i) < 43 else "generated")
    if key and line.startswith("MASK "):
        _, count, union, hist = line.split(maxsplit=3)
        values = list(map(int, hist.strip()[1:-1].split(",")))
        assert len(values) == 8 and sum(values) == int(count)
        ports, arrays, sizes = data[key]
        arrays[int(union)] += 1
        sizes[int(union)] += int(count)
        for i, value in enumerate(values):
            ports[i] += value

assert len(data) == 4
print("pass,group,measure,none,lower,upper,both,meta,meta_lower,meta_upper,meta_both")
for (run, case), rows in sorted(data.items()):
    for name, row in zip(["ports", "copies", "ports_by_copy"], rows):
        print(run, case, name, *row, sep=",")

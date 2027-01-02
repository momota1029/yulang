"""Join the dynamic transfer counts to candidate locations in the math library."""
from bisect import bisect_left
from collections import Counter, defaultdict
import csv
from pathlib import Path
import sys

d, tag, dest = sys.argv[1:]
d = Path(d)
dest = Path(dest)
tree = {"before": "old", "after": "new"}[tag]
src = (d / tree / "lib/std/yumark/typeset.yu").read_bytes()
ends = [i for i, ch in enumerate(src) if ch == 10]
types = ["int", "bool", "str", "float", "rat"]
locations = defaultdict(set)
arms = defaultdict(Counter)
same = {}
with (dest / f"{tag}-copies.csv").open("w") as f:
    out = csv.writer(f, lineterminator="\n")
    out.writerow("case file line type copies equal".split())
    for trace in sorted((d / f"access-{tag}").glob("*.trace")):
        name = trace.stem
        copies, equal = Counter(), Counter()
        for s in trace.read_text().splitlines():
            event, _, data = s.partition(" ")
            if event == "span":
                slot, width, offset = map(int, data.split())
                locations[name,slot,width].add(offset)
            if event == "arms":
                pc, slot, width, n, count = map(int, data.split())
                key = name,pc,slot,width
                arms[key][n] += 1
                assert same.setdefault(key, count) == count
            if event == "move":
                file, line, pc, kind, n, hits = data.split()
                source = file, int(line), types[int(kind)]
                copies[source] += int(n)
                equal[source] += int(hits)
        for source in sorted(copies):
            out.writerow([name, *source, copies[source], equal[source]])
        print(tag, name, "copies", copies.total(), "equal", equal.total())

# The source offsets are file-relative. Only attribute sites where both
# the whole destination range and the conditional expression agree.
with (d / f"groups-{tag}.csv").open() as inp, (dest / f"{tag}-sites.csv").open("w") as f:
    rows = csv.reader(inp)
    out = csv.writer(f, lineterminator="\n")
    out.writerow([*next(rows), "executions", "identical", "offset", "candidate_line"])
    for row in rows:
        name, pc, slot, width, kind, total = row[:6]
        key = name,int(pc),int(slot),int(width)
        hits = arms.pop(key).total()
        assert hits * int(width) == int(total)
        offset = line = ""
        matches = locations[name,int(slot),int(width)]
        if kind != "copy" and name == "math" and len(matches) == 1:
            pos, = matches
            if src[pos:].startswith((b"if ", b"case ")):
                offset, line = pos, bisect_left(ends, pos)+1
        out.writerow([*row, hits, same[key], offset, line])
    assert not arms

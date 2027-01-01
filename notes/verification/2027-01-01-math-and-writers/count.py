"""Map actual dispatches to the smallest enclosing expansion. Not an instruction time."""
import sys
from pathlib import Path
from collections import Counter

lib = (Path(sys.argv[1]) / "lib/std/yumark/typeset.yu").read_bytes()
records, hits = [], {}
for line in Path(sys.argv[2]).read_text().splitlines():
    op, *args = line.split() or [""]
    if op == "body":
        records.append(tuple(map(int, args)))
    elif op == "steps":
        assert not hits
        size = int(args[0])
    elif op == "hit":
        hits[int(args[0])] = int(args[1])
    elif op == "sites":
        print("# host locations, distinct roots, total source bytes", *args)
    else:
        raise ValueError(line[:150])

declarations = []
current = "file"
for i, line in enumerate(lib.decode().splitlines(), 1):
    if line.startswith(("my ", "our ", "pub ")):
        current = line.split(" ", 1)[1].split("(")[0].split(" ")[0]
    declarations.append(current)
owner = ["outside"] * size
counts, total = Counter(), Counter()
for i, j, length, start, end in records:
    assert 0 <= i <= j <= size
    name = declarations[lib.count(b"\n", 0, start)] if length == len(lib) else "other"
    counts[name] += 1
    total[name] += j-i
    for k in range(i,j):
        if owner[k] == "outside":
            owner[k] = name
emitted = Counter(owner)
visits = Counter()
for pc,n in hits.items():
    visits[owner[pc]] += n
print("# steps, dispatches", size, sum(hits.values()))
print("definition\texpansions\tsteps_with_children\town_steps\town_dispatches")
for name in sorted(emitted, key=lambda n:(-visits[n],n)):
    print(name, counts[name], total[name], emitted[name], visits[name], sep="\t")

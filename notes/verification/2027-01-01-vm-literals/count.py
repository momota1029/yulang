"""Count actual reads and simulate direct-mapped, run-local single-entry lookups."""
from collections import Counter
from pathlib import Path
import sys

sizes = [64, 256, 1024, 4096, 16384]
for name in sys.argv[1:]:
    slots = runs = distinct = arms = 0
    offsets, types, hits = Counter(), Counter(), Counter()
    seen = set()
    for line in Path(name).open():
        if line.startswith("start "):
            runs += 1
            slots += int(line.split()[1])
            seen.clear()
            caches = {n: [None] * n for n in sizes}
            continue
        dest, offset, kind = line.split()
        index = int(dest)
        pos = (index, int(offset))
        types[kind] += 1
        if kind == "bit" and pos[1] in (2, 4):
            arms += 1
        offsets[pos[1]] += 1
        if pos not in seen:
            seen.add(pos)
            distinct += 1
        for n, table in caches.items():
            bucket = index % n
            if table[bucket] == pos:
                hits[n] += 1
            else:
                table[bucket] = pos
    total = types.total()
    print(Path(name).stem, "sessions", runs, "slots", slots, "reads", total, "distinct", distinct, "bit_arms", arms)
    print("offset", dict(sorted(offsets.items())))
    print("type", dict(sorted(types.items())))
    print("hits", dict(sorted(hits.items())))

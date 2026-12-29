"""Extract allocation deltas for each measured edit from a single test run."""
from pathlib import Path
import sys

prefix = sys.argv[1]
times = [tuple(map(int, row.split())) for row in Path(prefix + ".clocks").read_text().splitlines()]
counts = [tuple(map(int, row.split())) for row in Path(prefix + ".counts").read_text().splitlines()]
assert len(times) == len(counts) == 122
rows = [row.split() for row in Path(prefix + ".matched").read_text().splitlines()]
assert len(rows) == 24
for fields in rows:
    if fields[1] == "0":
        continue
    elapsed, cpu = int(fields[5]), int(fields[8])
    i, = [
        i for i, ((a, t, u), (b, v, w)) in enumerate(zip(times, times[1:]))
        if a == b and (v - t, w - u) == (elapsed, cpu)
    ]
    delta = [y - x for x, y in zip(counts[i], counts[i + 1], strict=True)]
    assert len(delta) == 5 and min(delta) >= 0 and delta[0] > 0
    print(*fields[:4], *delta)

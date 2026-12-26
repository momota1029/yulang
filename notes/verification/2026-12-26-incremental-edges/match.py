"""Match elapsed nanoseconds from the test to a unique pair of calls on a single thread."""
from pathlib import Path
import sys

log, clocks = map(Path, sys.argv[1:])
stamps = {}
for line in clocks.read_text().splitlines():
    thread, wall, cpu = map(int, line.split())
    assert (thread, wall) not in stamps
    stamps[thread, wall] = cpu


def cpu_time(delta):
    matches = [
        (t, start, start + delta, stamps[t, start + delta] - cpu)
        for (t, start), cpu in stamps.items()
        if (t, start + delta) in stamps
    ]
    assert len(matches) == 1, (delta, matches)
    return matches[0]


text = log.read_text()
assert "test result: ok. 1 passed;" in text
seen = set()
for line in text.splitlines():
    fields = line.split(" ... ")[-1].split()
    if not fields or fields[0] not in {"first", "middle", "last"}:
        continue
    assert len(fields) in (7, 8)
    key = tuple(fields[:3])
    assert key not in seen
    seen.add(key)
    wall = list(map(int, fields[5:]))
    times = [cpu_time(delta) for delta in wall if delta]
    assert len({t for t, *_ in times}) == 1
    assert all(a[2] <= b[1] for a, b in zip(times, times[1:]))
    print(*fields[:5], *wall, *(["-"] if len(wall) == 2 else []),
          *(t[3] for t in times), *(["-"] if len(times) < 3 else []))
assert len(seen) == 24

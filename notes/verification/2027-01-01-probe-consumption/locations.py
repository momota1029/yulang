"""Summarize caller locations in the instrumented baseline (including injected lines)."""
from collections import Counter
from pathlib import Path
import sys

cases = []
events, size = Counter(), Counter()
for line in Path(sys.argv[1]).read_text().splitlines():
    p = line.split()
    if not p:
        continue
    if p[0] == "CASE":
        if len(cases) == 3:
            break
        cases.append(p[1])
    elif cases and p[0] in ("S", "Y"):
        key = p[1].split("/script/")[-1] + ":" + p[2] if p[0] == "S" else "accepted"
        events[key] += 1
        size[key] += int(p[-1])
assert cases == ["stationarity", "pcatools", "regression"]
print("location,events,ports")
for key, n in events.most_common():
    print(f"{key},{n},{size[key]}")

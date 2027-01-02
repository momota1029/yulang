"""Sum medians within each call as a sensitivity check for scheduling pauses."""
from collections import Counter
import csv
import json
from statistics import median
import sys

out = csv.writer(sys.stdout, lineterminator='\n')
columns = 'calls before_ns fused_ns prefix_ns faster equal slower'.split()
out.writerow(['pass', 'case', *columns])
case = None
stream = iter(sys.stdin)
for line in stream:
    if line.startswith('CASE '):
        if case is not None:
            out.writerow([*case, *(data[k] for k in columns)])
        case = line.split()[1:]
        data = Counter()
    if line.startswith('WORK '):
        if json.loads(line[5:])[9]:  # Repeated division output, timings omitted.
            continue
        raw = {}
        for _ in range(12):
            kind, run, side, ns = next(stream).split(maxsplit=3)
            assert kind == 'TIME'
            raw[int(side), int(run)] = json.loads(ns)[-1]
        assert len(raw) == 12
        a, b, c = [median(raw[s, r] for r in (1, 2, 3)) for s in range(3)]
        data.update(calls=1, before_ns=a, fused_ns=b, prefix_ns=c,
                    faster=int(c < a), equal=int(c == a), slower=int(c > a))
out.writerow([*case, *(data[k] for k in columns)])

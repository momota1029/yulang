import csv
from pathlib import Path
from statistics import median
import sys

with Path(sys.argv[1]).open() as f:
    rows = list(csv.DictReader(f))
assert len(rows) == 3*2*112
print('case median_ms min_ms max_ms')
for case in sorted({r['case'] for r in rows}):
    samples = []
    for i in range(3):
        sub = [r for r in rows if r['case'] == case and int(r['session']) == i]
        assert [int(r['run']) for r in sub] == list(range(112))
        ns = [int(r['ns']) for r in sub]
        samples.append(median(median(ns[j:j+16]) for j in range(16,112,16))/1e6)
    print(case, *(round(f(samples),6) for f in (median, min, max)))

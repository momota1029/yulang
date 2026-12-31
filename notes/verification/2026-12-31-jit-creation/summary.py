"""Pool the two three-session series, including the calls before generation."""
import csv
from pathlib import Path
from statistics import median
import sys

folder = Path(sys.argv[1])
with (folder / 'probe.txt').open() as f:
    checks = [line.split() for line in f if line.startswith('compare ')]
assert len(checks) == 20 and len({r[-1] for r in checks}) == 1
for flag in ['true', 'false']:
    values = [sum(map(int, r[5:8])) for r in checks if r[1] != '0' and r[2] == flag]
    print('probe_ns', flag, min(values), median(values), max(values))

series = []
for name in ('series', 'repeat'):
    with (folder / f'{name}.csv').open() as f:
        records = list(csv.DictReader(f))
    for i in range(3):
        series.append([[r for r in records if int(r['session']) == i and r['engine'] == k]
                       for k in ('base', 'jit')])

print('clock runs old_ms new_ms old_min old_max new_min new_max median_ratio faster')
for key in ('ns', 'cpu_ns'):
    def times(r):
        return [int(x[key])/1e6 for x in r]
    for label, reduce in [('1', lambda x: x[0]), ('2-7', lambda x: median(x[1:7])),
                          ('8', lambda x: x[7]), ('9-32', lambda x: median(x[8:])),
                          ('sum8', lambda x: sum(x[:8])), ('sum16', lambda x: sum(x[:16])),
                          ('sum32', sum)]:
        a, b = zip(*[(reduce(times(x)), reduce(times(y))) for x, y in series])
        ratios = [x/y for x, y in zip(a, b)]
        print(key, label, *(round(t, 6) for t in (median(a), median(b),
              min(a), max(a), min(b), max(b), median(ratios))), sum(x > 1 for x in ratios))

print('case old_ms new_ms median_ratio min_ratio max_ratio')
for name in ['bank', 'gcd', 'knapsack', 'log']:
    values = []
    for i in range(3):
        with (folder / f'follow-{i}.csv').open() as f:
            rows = [r for r in csv.DictReader(f) if r['case'] == name and int(r['group']) >= 0]
            assert len(rows) == 16
            values.append([median(float(r[k]) for r in rows)
                           for k in ('old_ns', 'new_ns', 'median')])
    a, b, ratios = zip(*values)
    print(name, *(round(t, 6) for t in (median(a)/1e6, median(b)/1e6,
          median(ratios), min(ratios), max(ratios))))

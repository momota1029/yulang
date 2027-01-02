"""Aggregate paired hot-map timings per pass, after checking case order."""
from collections import Counter, defaultdict
import csv
import sys

groups = defaultdict(Counter)
cases = []
case = None
for line in sys.stdin:
    if line.startswith("CASE "):
        _, p, i = line.split()
        case = int(p), int(i)
        cases.append(case)
    elif case is not None:
        event, *fields = line.split()
        if event == "CELLS":
            only, wide, n, e, sites, keys, positive, cone, edges = map(int, fields)
            row = groups[case[0], only, wide]
            row.update(calls=1, slots=n, edges=e, sites=sites, keys=keys,
                       positive=positive, cone=cone, cone_edges=edges)
        else:
            assert event == 'LOCAL' and only
            sample, old, ns = map(int, fields)
            row[f'{"old" if old else "new"}{sample}'] += ns
            row['pairs'] += old
assert cases == [(p, i) for p in (1, 2) for i in range(43)]
w = csv.writer(sys.stdout, lineterminator='\n')
fields = "calls slots edges sites keys positive cone cone_edges".split()
fields += [f'{v}{i}' for i in range(4) for v in ('old', 'new')]
w.writerow(["pass", "only_cells", "wide", *fields])
for k, row in sorted(groups.items()):
    assert row['pairs'] == 4 * row['calls'] * k[1]
    w.writerow([*k, *(row[f] for f in fields)])

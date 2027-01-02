"""Aggregate same-run exclusive intervals before taking medians."""
from collections import Counter, defaultdict
import csv
from statistics import median
import sys

data = defaultdict(Counter)
for r in csv.DictReader(sys.stdin):
    p, case = int(r['pass']), int(r['case'])
    for group in ('all', 'large' if case < 3 else 'rest'):
        c = data[p,group,r['level'],r['group']]
        c.update({k:int(r[k]) for k in ['calls','ops','1','2','3']})

out = csv.writer(sys.stdout, lineterminator='\n')
out.writerow('pass size level group calls ops ms min_ms max_ms pct min_pct max_pct'.split())
for (p, group, level, name), c in sorted(data.items()):
    def stats(xs):
        return [f'{f(xs):.4f}' for f in (median,min,max)]
    total = [sum(row[str(i)] for (q,size,l,g),row in data.items() if (q,size,l)==(p,group,'scope'))
             for i in range(1,4)]
    ns = [c[str(i)] for i in range(1,4)]
    out.writerow([p,group,level,name,c['calls'],c['ops'],*stats([x/1e6 for x in ns]),
                  *stats([100*x/y for x,y in zip(ns,total)])])

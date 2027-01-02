"""Upper bounds on *signed* gain if every triggered job pays the fee."""
from collections import Counter
import csv
from statistics import median
import sys

from overlap import thresholds, fees

rows = list(csv.DictReader(sys.stdin))
writer = csv.writer(sys.stdout, lineterminator='\n')
writer.writerow('pass inputs returns starts no_solve gross_ms break_even_us fee_us net_ms pct min_pct max_pct'.split())
for p in (1, 2):
    for group, cases in [('all', range(43)), ('large', range(3)), ('rest', range(3,43))]:
        runs = [Counter() for _ in range(4)]
        for r in rows:
            if int(r['pass']) == p and int(r['case']) in cases:
                runs[int(r['run'])].update({k:int(v) for k,v in r.items()})
        for n in thresholds:
            starts, = {r[f'start_{n}'] for r in runs}
            misses, = {r[f'miss_{n}'] for r in runs}
            gross = [r[f'possible_{n}'] for r in runs[1:]]
            assert all(0 <= g <= r['first_0_gain'] for g,r in zip(gross,runs[1:]))
            limit = f'{median(gross)/starts/1000:.3f}' if starts else ''
            for us in fees:
                net = [g - us*1000*starts for g in gross]
                share = [100*t/r['total'] for t,r in zip(net,runs[1:])]
                assert all(t <= r[f'first_{us}_gain'] for t,r in zip(net,runs[1:]))
                writer.writerow([p, group, n, starts, misses, f'{median(gross)/1e6:.4f}',
                                 limit, us, f'{median(net)/1e6:.4f}',
                                 *(f'{f(share):.4f}' for f in (median,min,max))])

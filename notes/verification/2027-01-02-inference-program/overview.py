"""Check per-input work counts and sum selected disjoint spans before taking medians."""
from collections import Counter
import csv
from pathlib import Path
from statistics import median
import sys


def read(path):
    with path.open() as f:
        records = list(csv.DictReader(f))
    counts = Counter()
    for r in records:
        counts[r['pass'], r['case'], r['scope']] += int(r['calls'])
    for p in ('1', '2'):
        for i in map(str, range(43)):
            def n(k):
                return counts[p, i, k]
            assert n('outside') == 1
            assert n('I') == sum(n(k) for k in 'myhd')
            assert n('O') == n('A')
    return records, counts


root = Path(sys.argv[1])
out = csv.writer(sys.stdout, lineterminator='\n')
out.writerow('build pass scopes median_ms min_ms max_ms median_pct min_pct max_pct'.split())
for mode in ('profile', 'profile-plan', 'profile-atom', 'profile-repeat'):
    rows, counts = read(root / (mode + '.csv'))
    if mode == 'profile':
        reference = counts
    for (p, i, k), original in reference.items():
        if mode in ('profile-atom','profile-repeat') and k in ('A', 'O'):
            assert counts[p,i,k] <= original
        else:
            assert counts[p,i,k] == original, (mode,p,i,k,original,counts[p,i,k])
    if mode in ('profile-atom','profile-repeat'):
        if mode == 'profile-atom':
            split_counts = counts
        else:
            assert counts == split_counts
        file = 'overlap.csv' if mode == 'profile-atom' else 'overlap-repeat.csv'
        with (root / file).open() as f:
            for row in csv.DictReader(f):
                p,i = row['pass'],row['case']
                own = 'own' + row['run']
                total = sum(int(r[own]) for r in rows if (r['pass'],r['case']) == (p,i))
                assert total == int(row['total'])
                assert counts[p,i,'C'] == int(row['components'])
                assert counts[p,i,'S'] >= int(row['solves'])
    for p in ('1', '2'):
        def series(keys):
            return [sum(int(r['own'+str(j)]) for r in rows
                        if r['pass'] == p and (keys is None or r['scope'] in keys)) / 1e6
                    for j in range(1,4)]
        total = series(None)
        groups = [list('TOA'), list('IBQmyhd'), list('NGPR')]
        if mode == 'profile-plan':
            groups[0] += ['apply_'+c for c in 'lrgcekf']
        if mode in ('profile-atom','profile-repeat'):
            groups += [list('CJWYKDZMqs'), list('ZMqs'), list('YK')]
        for keys in groups:
            values = series(keys)
            shares = [100*x/y for x,y in zip(values, total)]
            out.writerow([mode,p,'+'.join(keys),
                          *(f'{f(xs):.4f}' for xs in (values, shares) for f in (median,min,max))])

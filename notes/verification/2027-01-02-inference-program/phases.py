"""Exclusive time in dynamic scopes. Never charge a nested call twice."""
from collections import Counter, defaultdict
import csv
import sys


def check(seq, total):
    calls, cost, inside = Counter(), Counter(), Counter()
    stack = []
    for i,(key,stop,ns) in enumerate(seq):
        while stack and stack[-1][1] == i:
            stack.pop()
        assert i < stop <= (stack[-1][1] if stack else len(seq))
        if key in ('M','s','q','K'):
            expected = 'Y' if key == 'K' else 'Z'
            if not stack or stack[-1][0] != expected:
                key = 'other_' + key
        if key in ('l','r','g','c','e','k','f'):
            # Attribute the new probes to their nearest original scope.
            parent = next((k for k,stop in reversed(stack)
                           if not k.startswith(('apply_', 'elsewhere_'))), None)
            key = ('apply_' if parent == 'A' else 'elsewhere_') + key
        if key == 'P' and (not stack or stack[-1][0] != 'T'):
            key = 'other_parse'
        if stack:
            cost[stack[-1][0]] -= ns
        calls[key] += 1
        cost[key] += ns
        if not any(k == key for k,end in stack):
            inside[key] += ns
        stack.append((key,stop))
    assert all(v >= 0 for v in cost.values())
    assert sum(cost.values()) <= total
    cost['outside'] = total - sum(cost.values())
    inside['outside'] = cost['outside']
    calls['outside'] = 1
    return {k: (n,cost[k],inside[k]) for k,n in calls.items()}


def read(path):
    result = {}
    seq = []
    key = None
    with open(path) as f:
        for line in f:
            if line.startswith('CASE '):
                if key is not None:
                    result[key] = check(seq, wall)
                p,i,cpu,wall = map(int,line.split()[1:])
                key = p,i
                seq = []
            else:
                tag,stop,ns = line.split()
                seq.append((tag,int(stop),int(ns)))
    result[key] = check(seq,wall)
    assert list(result) == [(p,i) for p in (1,2) for i in range(43)]
    return result


def merge(paths):
    assert len(paths) == 4
    runs = list(map(read, paths))
    out = csv.writer(sys.stdout, lineterminator='\n')
    out.writerow(['pass', 'case', 'scope', 'calls', *(f'{v}{i}' for v in ['own','inside'] for i in range(4))])
    for key, group in runs[0].items():
        assert all(run[key].keys() == group.keys() for run in runs)
        for k,(n,_,_) in sorted(group.items()):
            assert all(run[key][k][0] == n for run in runs), (key,k)
            out.writerow([*key,k,n,*(run[key][k][i] for i in (1,2) for run in runs)])


def summarize():
    from statistics import median
    rows = defaultdict(Counter)
    for r in csv.DictReader(sys.stdin):
        for group in ('all', 'large' if int(r['case']) < 3 else 'rest'):
            p, k = r['pass'],r['scope']
            values = {key:int(v) for key,v in r.items() if key not in ['case','pass','scope']}
            rows[p,group,k].update(values)
            rows[p,group,'check'].update({k:v for k,v in values.items() if k.startswith('own')})
    out = csv.writer(sys.stdout, lineterminator='\n')
    out.writerow('pass size scope calls ms min_ms max_ms percent min_percent max_percent inside_ms'.split())
    for (p,size,k), data in sorted(rows.items()):
        def arr(row, prefix='own'):
            return [row[prefix+str(i)] / 1e6 for i in range(1,4)]
        total = arr(rows[p,size,'check'])
        times = arr(data)
        def fmt(seq):
            return [f'{f(seq):.4f}' for f in [median, min, max]]
        share = [100*x/y for x,y in zip(times,total)]
        inclusive = f"{median(arr(data, 'inside')):.4f}" if k != 'check' else ''
        out.writerow([p,size,k,data['calls'], *fmt(times), *fmt(share), inclusive])


if __name__ == '__main__':
    if sys.argv[1:]:
        merge(sys.argv[1:])
    else:
        summarize()

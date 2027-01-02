"""Aggregate work by case and times by port count, reachability and seed path."""
from collections import Counter, defaultdict
import csv
import json
from pathlib import Path
from statistics import median
import sys

folder = Path(sys.argv[1])
total = defaultdict(Counter)
durations = defaultdict(Counter)
cases = []
names = 'ports reached leaves single baseline_rows second_rows third_rows order open duplicate no_arrow no_root entry_bytes'.split()
phases = 'allocate divisions seeds collect drop total'.split()
if '--direct' in sys.argv:
    variants = ('before', 'fused', 'prefix')
elif '--chains' in sys.argv:
    variants = ('fused', 'single', 'prefix')
else:
    variants = ('before', 'sparse', 'fused')


def sample(stream):
    frame_counts = defaultdict(Counter)
    case = None
    for line in stream:
        if line.startswith("CASE "):
            _, p, i = line.split()
            case = int(p), int(i)
            cases.append(case)
        elif case is None:
            continue
        elif line.startswith('COUNT '):
            before, after, leaf, edges = json.loads(line[6:])
            assert 0 <= after <= before and 0 <= leaf <= edges
            frame_counts[case].update(calls=1, before=before, after=after, leaf=leaf, edges=edges)
        elif line.startswith('WORK '):
            values = json.loads(line[5:])
            assert len(values) == len(names)
            w = dict(zip(names, values))
            assert w.pop('entry_bytes') == 16
            n = w['ports']
            assert w['baseline_rows'] == w['third_rows'] == n
            assert w['reached'] <= w['second_rows'] <= n
            total[case].update(w, calls=1)
            groups = ['all', 'small' if n <= 32 else 'medium' if n <= 128 else 'large',
                      'quarter' if 4*w['reached'] <= n else 'over_quarter',
                      'skip' if w['no_root'] or w['no_arrow'] else 'walk']
            if w['duplicate']:
                continue
            records = set()
            for _ in range(12):
                kind, run, side, data = next(stream).split(maxsplit=3)
                assert kind == 'TIME' and (run, side) not in records
                records.add((run, side))
                values = json.loads(data)
                assert len(values) == len(phases)
                for group in groups:
                    key = case[0], group, int(run), variants[int(side)]
                    durations[key].update(dict(zip(phases, values)), calls=1)
        else:
            raise ValueError(line[:200])
    assert cases == [(p, i) for p in (1, 2) for i in range(43)]
    if '--direct' in sys.argv:
        with (folder/'frames.csv').open('w') as f:
            w = csv.writer(f, lineterminator='\n')
            keys = ['calls', 'before', 'after', 'leaf', 'edges']
            w.writerow(['pass', 'case', *keys])
            for key in cases:
                c = frame_counts[key]
                assert c['calls'] == total[key]['calls']
                w.writerow([*key, *(c[k] for k in keys)])
    with (folder/'work.csv').open('w') as f:
        w = csv.writer(f, lineterminator='\n')
        w.writerow(['pass', 'case', 'calls', *names[:-1]])
        for key in cases:
            c = total[key]
            w.writerow([*key, c['calls'], *(c[t] for t in names[:-1])])
    with (folder/'local.csv').open('w') as f:
        w = csv.writer(f, lineterminator='\n')
        w.writerow(['pass', 'group', 'run', 'variant', 'calls', *phases])
        for key, c in sorted(durations.items()):
            w.writerow([*key, c['calls'], *(c[t] for t in phases)])


def summarize():
    with (folder/'local.csv').open() as f:
        rows = {(r['pass'], r['group'], int(r['run']), r['variant']): r for r in csv.DictReader(f)}
    w = csv.writer(sys.stdout, lineterminator='\n')
    w.writerow(['pass', 'group', 'variant', 'calls', *phases, 'delta', 'min', 'max'])
    for p, group in sorted({k[:2] for k in rows}):
        for variant in variants:
            runs = [rows[p, group, r, variant] for r in range(1, 4)]
            times = [[int(r[k])/16/1e6 for r in runs] for k in phases]
            if variant == variants[0]:
                prior = times[-1]
            delta = [100*(x/y-1) for x, y in zip(times[-1], prior)]
            w.writerow([p, group, variant, runs[0]['calls'],
                        *(f'{median(v):.5f}' for v in times),
                        *(f'{f(delta):+.2f}' for f in (median, min, max))])


if '--read' in sys.argv:
    sample(sys.stdin)
summarize()

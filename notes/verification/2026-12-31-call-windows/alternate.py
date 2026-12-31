"""Alternate old and new for every run and reverse the order for each pair."""
from contextlib import ExitStack
import csv
from decimal import Decimal
import os
from pathlib import Path
from statistics import median, quantiles
from subprocess import Popen, PIPE
import sys

names = ('errors', 'concat', 'bst', 'bank')


def measure(root):
    assert len(os.sched_getaffinity(0)) == 1
    daily = Path(__file__).resolve().parent.parent / '2026-12-30-ssa/daily.csv'
    with daily.open() as f:
        expected = {r['case']: Decimal(r['result']) for r in csv.DictReader(f)
                    if r['engine'] == 'base'}
    out = csv.writer(sys.stdout, lineterminator='\n')
    out.writerow('case group old_ns new_ns q1 median q3 cpu'.split())
    with ExitStack() as stack:
        jobs = [stack.enter_context(Popen([root / ('run-'+k)], cwd=root / 'control',
                text=True, stdin=PIPE, stdout=PIPE,
                env=dict(os.environ, YUAMI_CACHE='off', YULANG_CACHE='off')))
                for k in ('base', 'jit')]
        for p in jobs:
            assert p.stdout.readline() == 'ready\n'
        for name in names:
            for p in jobs:
                print(name, file=p.stdin, flush=True)
                assert p.stdout.readline().split() == ['case', 'registers']
            for group in range(-1, 16):
                entries = [[], []]
                for i in range(16):
                    for k in (i % 2, 1-i % 2):
                        p = jobs[k]
                        print('run', file=p.stdin, flush=True)
                        wall, cpu, value = p.stdout.readline().split()
                        assert Decimal(value) == expected[name]
                        entries[k].append((int(wall), int(cpu)))
                (old, a), (new, b) = [zip(*v) for v in entries]
                out.writerow([name, group, median(old), median(new),
                              *quantiles(x/y for x, y in zip(old, new)),
                              median(x/y for x, y in zip(a, b))])
            for p in jobs:
                print('end', file=p.stdin, flush=True)
                assert p.stdout.readline() == 'done\n'
        for p in jobs:
            p.stdin.close()
            assert p.wait(timeout=20) == 0


def summary(path):
    with path.open() as f:
        rows = list(csv.DictReader(f))
    assert len(rows) == len(names)*17
    print('case old_ms new_ms q1 median q3 cpu')
    for name in names:
        group = [r for r in rows if r['case'] == name]
        assert [int(r['group']) for r in group] == list(range(-1, 16))
        def series(key):
            return [float(r[key]) for r in group[1:]]
        times = [median(series(k))/1e6 for k in ('old_ns', 'new_ns')]
        data = [*times, *quantiles(series('median')), median(series('cpu'))]
        print(name, *(round(x, 6) for x in data))


if __name__ == '__main__':
    target = Path(sys.argv[1]).resolve()
    measure(target) if target.is_dir() else summary(target)

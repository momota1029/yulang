"""Run alternating pairs on one CPU and compare three independent session medians."""
from contextlib import ExitStack
import csv
from decimal import Decimal
import os
from pathlib import Path
from statistics import geometric_mean, median, quantiles
from subprocess import Popen, PIPE
import sys


def measure(root, control=False):
    assert len(os.sched_getaffinity(0)) == 1
    folder = root / 'cases'
    inputs = [(p.stem, Decimal(p.read_text())) for p in sorted(folder.glob('*.out'))]
    if control:
        daily = Path(__file__).resolve().parent.parent / '2026-12-30-ssa/daily.csv'
        with daily.open() as f:
            cases = {row['case']: Decimal(row['result'])
                     for row in csv.DictReader(f) if row['engine'] == 'base'}
        inputs = [(n, v) for n, v in inputs if n == 'unit']
        inputs.extend(('../control/'+p.stem, cases[p.stem])
                      for p in sorted((root / 'control').glob('*.yu')))
    assert len(inputs) == 17
    writer = csv.writer(sys.stdout, lineterminator='\n')
    if control:
        writer.writerow('case session block old_ns new_ns q1 ratio q3 cpu_ratio'.split())
    else:
        writer.writerow('case session round engine ns cpu_ns'.split())
    for session in range(2 if control else 3):
        with ExitStack() as stack:
            jobs = {k: stack.enter_context(Popen([root / ('run-'+k)], cwd=folder,
                    text=True, stdin=PIPE, stdout=PIPE,
                    env=dict(os.environ, YUAMI_CACHE='off', YULANG_CACHE='off')))
                    for k in ('base', 'jit')}
            for p in jobs.values():
                assert p.stdout.readline() == 'ready\n'
            for name, expected in (inputs if session % 2 == 0 else reversed(inputs)):
                for p in jobs.values():
                    print(name, file=p.stdin, flush=True)
                    assert p.stdout.readline().split() == ['case', 'registers'], name
                block = []
                for turn in range(144 if control else 6):
                    pair = {}
                    for k in (jobs if (session+turn) % 2 == 0 else reversed(jobs)):
                        p = jobs[k]
                        print('run', file=p.stdin, flush=True)
                        wall, cpu, value = p.stdout.readline().split()
                        assert Decimal(value) == expected, (name, k, value, expected)
                        assert min(int(wall), int(cpu)) > 0
                        if control:
                            pair[k] = int(wall), int(cpu)
                        else:
                            writer.writerow([name, session, turn, k, wall, cpu])
                    if control and turn >= 16:
                        block.append((*pair['base'], *pair['jit']))
                        if len(block) == 16:
                            x, a, y, b = zip(*block)
                            ratios = [m/n for m, n in zip(x, y)]
                            cpu = [m/n for m, n in zip(a, b)]
                            writer.writerow([Path(name).name, session, turn//16-1, median(x),
                                             median(y), *quantiles(ratios), median(cpu)])
                            block.clear()
                for p in jobs.values():
                    print('end', file=p.stdin, flush=True)
                    assert p.stdout.readline() == 'done\n'
                sys.stdout.flush()
            for p in jobs.values():
                p.stdin.close()
                assert p.wait(timeout=20) == 0


def controls(rows):
    names = sorted({r['case'] for r in rows})
    assert len(names) == 17 and len(rows) == 17*2*8
    print('case ratio_0 ratio_1 cpu_0 cpu_1')
    values = []
    for name in names:
        def series(column, session):
            group = [r for r in rows if r['case'] == name and int(r['session']) == session]
            assert [int(r['block']) for r in group] == list(range(8))
            return median(float(r[column]) for r in group)
        pair = [series(c, i) for c in ('ratio', 'cpu_ratio') for i in (0, 1)]
        if name != 'unit':
            values.append(pair)
        print(name, *(round(x, 5) for x in pair))
    print('daily_geomean', *(round(geometric_mean(xs), 5) for xs in zip(*values)))


def report(path):
    with path.open() as f:
        rows = list(csv.DictReader(f))
    names = sorted({r['case'] for r in rows})
    if 'block' in rows[0]:
        return controls(rows)
    assert len(names) == 17 and len(rows) == 17*3*6*2
    print("case old_ms new_ms speedup min_speedup max_speedup first_old_ms first_new_ms cpu_speedup")
    for name in names:
        def series(engine, column='ns', first=False):
            result = []
            for session in range(3):
                group = [r for r in rows if r['case'] == name and r['engine'] == engine
                         and int(r['session']) == session]
                assert [int(r['round']) for r in group] == list(range(6))
                values = [int(r[column])/1e6 for r in group]
                result.append(values[0] if first else median(values[1:]))
            return result
        keys = ('base', 'jit')
        x, y = map(series, keys)
        old, new = median(x), median(y)
        ratios = [a/b for a, b in zip(x, y)]
        cold = [median(series(k, first=True)) for k in keys]
        cpu = [median(series(k, 'cpu_ns')) for k in keys]
        print(name, *(round(t, 6) for t in
              (old, new, old/new, min(ratios), max(ratios), *cold, cpu[0]/cpu[1])))


if __name__ == '__main__':
    p = Path(sys.argv[1]).resolve()
    measure(p, sys.argv[2:] == ['control']) if p.is_dir() else report(p)

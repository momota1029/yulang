"""Cost of the first thirty-two calls to the same account program."""
from contextlib import ExitStack
import csv
import os
from pathlib import Path
from statistics import median
from subprocess import Popen, PIPE
import sys


def run(root):
    assert len(os.sched_getaffinity(0)) == 1
    out = csv.writer(sys.stdout, lineterminator='\n')
    out.writerow(('session', 'run', 'engine', 'ns', 'cpu_ns'))
    for session in range(3):
        with ExitStack() as stack:
            jobs = {k: stack.enter_context(Popen([root / ('run-'+k)], cwd=root / 'control',
                    text=True, stdin=PIPE, stdout=PIPE,
                    env=dict(os.environ, YUAMI_CACHE='off', YULANG_CACHE='off')))
                    for k in ('base', 'jit')}
            for p in jobs.values():
                assert p.stdout.readline() == 'ready\n'
                print('bank', file=p.stdin, flush=True)
                assert p.stdout.readline().split() == ['case', 'registers']
            for i in range(1, 33):
                for k in (jobs if (session+i) % 2 else reversed(jobs)):
                    p = jobs[k]
                    print('run', file=p.stdin, flush=True)
                    wall, cpu, value = p.stdout.readline().split()
                    assert value == '5170300'
                    out.writerow((session, i, k, wall, cpu))
            for p in jobs.values():
                print('end', file=p.stdin, flush=True)
                assert p.stdout.readline() == 'done\n'
                p.stdin.close()
                assert p.wait(timeout=20) == 0


def report(source):
    with source.open() as f:
        rows = list(csv.DictReader(f))
    assert len(rows) == 3 * 32 * 2
    times = {}
    for k in ('base', 'jit'):
        times[k] = []
        for i in range(3):
            group = [r for r in rows if int(r['session']) == i and r['engine'] == k]
            assert [int(r['run']) for r in group] == list(range(1, 33))
            times[k].append([int(r['ns'])/1e6 for r in group])
    print('runs old_ms new_ms speedup min_speedup max_speedup')
    for name, fn in [('1', lambda x: x[0]), ('2-7', lambda x: median(x[1:7])),
                     ('8', lambda x: x[7]), ('9-32', lambda x: median(x[8:])),
                     ('sum8', lambda x: sum(x[:8])), ('sum16', lambda x: sum(x[:16])),
                     ('sum32', sum)]:
        old, new = ([fn(x) for x in times[k]] for k in ('base', 'jit'))
        a, b = median(old), median(new)
        ratios = [x/y for x, y in zip(old, new)]
        print(name, *(round(x, 6) for x in (a, b, a/b, min(ratios), max(ratios))))


if __name__ == '__main__':
    target = Path(sys.argv[1]).resolve()
    run(target) if target.is_dir() else report(target)

"""Alternate the two uninstrumented release builds once per distinct input."""
from contextlib import ExitStack
import csv
import os
from pathlib import Path
from statistics import median
from subprocess import PIPE, Popen
import sys


def run(d):
    assert len(os.sched_getaffinity(0)) == 1
    cases = d / 'many'
    names = sorted(p.stem for p in cases.glob('*.yu') if p.stem != 'bank37')
    assert len(names) == 26
    print('session,engine,case,first,steps,builds,bytes,build_ns,first_event_ns,tail_ns,total_ns')
    for session in range(3):
        with ExitStack() as stack:
            jobs = {v: stack.enter_context(Popen([d / ('builds-'+v)], cwd=cases,
                        stdin=PIPE, stdout=PIPE, text=True)) for v in ('base', 'jit')}
            for p in jobs.values():
                assert p.stdout.readline() == 'ready\n'
            order = names if session % 2 == 0 else names[::-1]
            for i, name in enumerate(['bank37', *order]):
                for v in (jobs if (session+i) % 2 == 0 else reversed(jobs)):
                    p = jobs[v]
                    print(name, file=p.stdin, flush=True)
                    record = p.stdout.readline().strip()
                    assert record.split(',')[0] == name, (v, name, record)
                    print(session, v, record, sep=',', flush=True)
            for p in jobs.values():
                p.stdin.close()
                assert p.wait(timeout=20) == 0


def report(path):
    with path.open() as f:
        rows = list(csv.DictReader(f))
    assert len(rows) == 3*2*27
    d = {(r['session'], r['engine'], r['case']): r for r in rows}
    names = sorted({r['case'] for r in rows})
    for s in ('0', '1', '2'):
        for name in names:
            old, new = (d[s, k, name] for k in ('base', 'jit'))
            for field in ('first', 'steps', 'builds'):
                assert old[field] == new[field], (name, field, old, new)
    print('group metric pairs old_ms new_ms speedup min_ratio max_ratio faster')
    def group(key, items, fields):
        pairs = [(d[s, 'base', name], d[s, 'jit', name])
                 for s in ('0', '1', '2') for name in items]
        for metric in fields:
            x = [int(a[metric]) for a, b in pairs]
            y = [int(b[metric]) for a, b in pairs]
            ratios = [a/b for a, b in zip(x, y)]
            print(key, metric, len(x), *(round(t, 6) for t in
                  (median(x)/1e6, median(y)/1e6, median(ratios), min(ratios), max(ratios))),
                  sum(r > 1 for r in ratios))
    common = ['first_event_ns', 'tail_ns', 'total_ns']
    group('first', ['bank37'], common)
    group('bank', [n for n in names if n.startswith('bank') and n != 'bank37'], common)
    group('walk', [n for n in names if not n.startswith('ba')], ['build_ns', *common])
    group('batch', ['batch'], ['build_ns', *common])
    print('case first steps builds old_bytes new_bytes')
    for name in names:
        old, new = (d['0', k, name] for k in ('base', 'jit'))
        print(name, old['first'], old['steps'], old['builds'], old['bytes'], new['bytes'])


if __name__ == '__main__':
    path = Path(sys.argv[1]).resolve()
    run(path) if path.is_dir() else report(path)

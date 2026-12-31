"""Time warm program invocations with fresh arrays, including answer formatting."""
import csv
import os
from pathlib import Path
from statistics import median
from subprocess import PIPE, Popen
import sys
from time import perf_counter_ns


def paired():
    xs = [-1] * 6889
    xs[0] = 0
    s = 0
    for i in range(6889):
        if i == 16:
            break
        xs[i] = i
        xs[i+1] = xs[i]+2
        s += xs[i+1]
    return s + xs[0]


def overlap():
    xs = [-1] * 6889
    xs[0] = 0
    s = 0
    for i in range(4096):
        j, k = i % 5, i % 7
        before = xs[k]
        xs[j] += 2
        middle = xs[j]
        xs[k] = xs[j] + 1
        s += xs[j] - middle + xs[k] - before
    return s + xs[0]


def dual():
    xs = [-1] * 6889
    xs[0] = 0
    ys = xs.copy()
    s = 0
    for i in range(4096):
        j = i % 127
        x = xs[j]
        xs[j] = ys[j]+1
        ys[j] = x+2
        s += xs[j]-ys[j]
    return s + xs[0] + ys[0]


def four():
    xs = [-1] * 6889
    xs[0] = 0
    s = 0
    for i in range(4096):
        xs[i] = i
        xs[i+1] = xs[i]+2
        xs[i+2] = xs[i+1]+3
        xs[i+3] = xs[i+2]+4
        s += xs[i+3]
    return s + xs[0]


cases = {f.__name__: f for f in (paired, overlap, dual, four)}
engines = ('yuami', 'node', 'python')


def measure(root):
    assert len(os.sched_getaffinity(0)) == 1
    folder = root / 'cases'
    rows = csv.writer(sys.stdout, lineterminator='\n')
    rows.writerow(('session', 'case', 'group', 'turn', 'order', 'engine', 'ns', 'result'))
    for session in range(3):
        kwargs = dict(cwd=folder, stdin=PIPE, stdout=PIPE, text=True)
        with Popen([root / 'run-jit'], **kwargs) as yu, Popen(
                ['node', Path(__file__).resolve().with_name('peer.mjs')], **kwargs) as js:
            jobs = {'yuami': yu, 'node': js}
            for p in jobs.values():
                assert p.stdout.readline().strip() == 'ready'
            for name in cases if session % 2 == 0 else reversed(cases):
                run = cases[name]
                expected = (folder / (name + '.out')).read_text().strip()
                for key, p in jobs.items():
                    print(name, file=p.stdin, flush=True)
                    assert p.stdout.readline().split() == ['case', 'registers' if key == 'yuami' else 'node']
                for group in range(-1, 6):
                    for turn in range(4):
                        seq = engines if turn % 2 == 0 else engines[::-1]
                        i = (session + turn + group) % 3
                        for order, key in enumerate(seq[i:] + seq[:i]):
                            if key != 'python':
                                p = jobs[key]
                                p.stdin.write('run\n' * 4)
                                p.stdin.flush()
                            for _ in range(4):
                                if key == 'python':
                                    start = perf_counter_ns()
                                    answer = str(run()) + '\n'
                                    ns = perf_counter_ns() - start
                                    answer = answer.strip()
                                else:
                                    ns, *_, answer = p.stdout.readline().split()
                                assert answer == expected and int(ns) > 0
                                rows.writerow((session, name, group, turn, order, key, ns, answer))
                for p in jobs.values():
                    print('end', file=p.stdin, flush=True)
                    assert p.stdout.readline().strip() == 'done'
            for p in jobs.values():
                p.stdin.close()
                assert p.wait(timeout=15) == 0


def report(path):
    with path.open() as f:
        rows = list(csv.DictReader(f))
    assert len(rows) == 3 * len(cases) * 7 * 16 * len(engines)
    print('case engine median_us min_us max_us')
    for case, run in cases.items():
        for engine in engines:
            sessions = []
            for session in range(3):
                values = [r for r in rows if r['engine'] == engine and
                          r['case'] == case and int(r['session']) == session]
                assert len(values) == 112 and {r['result'] for r in values} == {str(run())}
                groups = []
                for group in range(6):
                    ns = [int(r['ns']) for r in values if int(r['group']) == group]
                    assert len(ns) == 16
                    groups.append(median(ns))
                sessions.append(median(groups) / 1000)
            print(case, engine, *(round(fn(sessions), 4) for fn in (median, min, max)))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('require assertions')
    path = Path(sys.argv[1]).resolve()
    measure(path) if path.is_dir() else report(path)

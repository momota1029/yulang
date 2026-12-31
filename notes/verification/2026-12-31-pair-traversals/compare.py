"""Interleave three separate processes on one CPU. Yuami JIT compilation is timed."""
from contextlib import ExitStack
import csv
import os
from pathlib import Path
from statistics import median
from subprocess import PIPE, Popen
import sys

engines = ['base', 'jit', 'ocaml']
cases = 'branch captured carry divide dot negative remap repeat scalar scan slice swap'.split()


def measure(root):
    assert len(os.sched_getaffinity(0)) == 1
    out = csv.writer(sys.stdout, lineterminator='\n')
    out.writerow(['case', 'session', 'group', *engines, 'first_base', 'first_jit', 'first_ocaml'])
    for session in range(3):
        with ExitStack() as stack:
            jobs = {k: stack.enter_context(Popen(
                [root / ('run-' + k)], text=True, cwd=root / 'cases', stdin=PIPE, stdout=PIPE,
                env=dict(os.environ, YUAMI_CACHE='off', YULANG_CACHE='off'))) for k in engines}
            for k in engines[:2]:
                assert jobs[k].stdout.readline() == 'ready\n'
            for case in (cases if session % 2 == 0 else reversed(cases)):
                result = (root / 'cases' / (case + '.out')).read_text().strip()
                for k, p in jobs.items():
                    print(case, file=p.stdin, flush=True)
                    label = p.stdout.readline().split()
                    if k == 'ocaml':
                        assert label == ['ready']
                    else:
                        assert label[:2] == ['case', 'registers']
                for g in range(-1, 6):
                    times = {k: [] for k in engines}
                    offset = (session + g) % 3
                    order = engines[offset:] + engines[:offset]
                    for turn in range(4):
                        for k in order if turn % 2 == 0 else reversed(order):
                            p = jobs[k]
                            p.stdin.write('run\n' * 4)
                            p.stdin.flush()
                            for _ in range(4):
                                ns, *_, value = p.stdout.readline().strip().split('\t')
                                assert value == result and int(ns) > 0
                                times[k].append(int(ns))
                    initial = [times[k][0] if g == -1 else '' for k in engines]
                    out.writerow([case, session, g, *(median(times[k]) for k in engines), *initial])
                for k, p in jobs.items():
                    print('end', file=p.stdin, flush=True)
                    if k != 'ocaml':
                        assert p.stdout.readline() == 'done\n'
            for p in jobs.values():
                p.stdin.close()
                assert p.wait(timeout=10) == 0


def report(path):
    with path.open() as f:
        rows = list(csv.DictReader(f))
    assert len(rows) == len(cases) * 3 * 7
    print('case metric median min max')
    for case in cases:
        times = {k: [] for k in [*engines, 'speedup', 'jit_over_ocaml',
                                 'first_base', 'first_jit', 'first_ocaml']}
        for i in range(3):
            sub = [r for r in rows if r['case'] == case and int(r['session']) == i]
            assert [int(r['group']) for r in sub] == list(range(-1, 6))
            for k in engines:
                times['first_' + k].append(int(sub[0]['first_' + k]) / 1e6)
                times[k].append(median(float(r[k]) for r in sub[1:]) / 1e6)
            times['speedup'].append(times['base'][-1] / times['jit'][-1])
            times['jit_over_ocaml'].append(times['jit'][-1] / times['ocaml'][-1])
        for k, x in times.items():
            print(case, k, *(round(f(x), 6) for f in (median, min, max)))


if __name__ == '__main__':
    path = Path(sys.argv[1]).resolve()
    measure(path) if path.is_dir() else report(path)

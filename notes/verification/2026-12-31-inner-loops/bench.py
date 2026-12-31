"""Run paired, prechecked inputs from the first through the 112th VM."""
from contextlib import ExitStack
import csv
import os
from pathlib import Path
from statistics import median
from subprocess import PIPE, Popen, check_output
import sys

here = Path(__file__).resolve().parent
answers = dict(gcd=46432, bytes=2200, give=41961467, higher=64052, acc=4098,
               items=190173926, two=58748146)


def measure(root):
    assert len(os.sched_getaffinity(0)) == 1
    print("session,engine,case,run,elapsed_ns,cpu_ns")
    for session in range(3):
        with ExitStack() as stack:
            jobs = {k: stack.enter_context(Popen([root / ('run-'+k)], cwd=root / 'cases',
                    text=True, stdin=PIPE, stdout=PIPE,
                    env=dict(os.environ, YUAMI_CACHE='off', YULANG_CACHE='off')))
                    for k in ('base', 'jit')}
            for p in jobs.values():
                assert p.stdout.readline() == 'ready\n'
            for name in (answers if session % 2 == 0 else reversed(answers)):
                for p in jobs.values():
                    print(name, file=p.stdin, flush=True)
                    assert p.stdout.readline().split() == ['case', 'registers']
                for i in range(112):
                    for k in (jobs if (i+session) % 2 else reversed(jobs)):
                        p = jobs[k]
                        print('run', file=p.stdin, flush=True)
                        wall, cpu, value = map(int, p.stdout.readline().split())
                        assert value == answers[name], (name, k, value)
                        print(session, k, name, i, wall, cpu, sep=",")
                for p in jobs.values():
                    print('end', file=p.stdin, flush=True)
                    assert p.stdout.readline() == 'done\n'
                sys.stdout.flush()
            for p in jobs.values():
                p.stdin.close()
                assert p.wait(timeout=20) == 0
        for k, cmd in [('Python', [sys.executable, '-B', here/'peers.py']),
                       ('Node', ['node', here/'peers.cjs'])]:
            for line in check_output(cmd, text=True).splitlines():
                name, i, elapsed, value = line.split()
                assert int(value) == answers[name.removesuffix('_builtin')]
                print(session, k, name, i, elapsed, '', sep=',')


def report(source):
    data = {}
    with source.open() as f:
        for row in csv.DictReader(f):
            sample = data.setdefault((row['case'], row['engine']), [[], [], []])[int(row['session'])]
            assert int(row['run']) == len(sample)
            sample.append(int(row['elapsed_ns']) / 1e6)
    assert len(data) == len(answers)*2+7
    print("case engine warm_ms min_ms max_ms first_ms sum8_ms sum16_ms sum112_ms")
    for key, samples in sorted(data.items()):
        assert all(len(xs) == 112 for xs in samples)
        warm = [median(median(xs[i:i+16]) for i in range(16,112,16)) for xs in samples]
        cold = [median(sum(xs[:n]) for xs in samples) for n in (1, 8, 16, 112)]
        print(*key, *(round(x,6) for x in [median(warm), min(warm), max(warm), *cold]))


if __name__ == '__main__':
    target = Path(sys.argv[1]).resolve()
    measure(target) if target.is_dir() else report(target)

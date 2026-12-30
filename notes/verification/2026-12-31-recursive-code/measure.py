"""Two release JITs, alternating on one logical CPU. Preserve first-call times."""
from contextlib import ExitStack
import csv
from decimal import Decimal
import os
from pathlib import Path
from statistics import median, geometric_mean
from subprocess import Popen, PIPE
import sys


def cases(root, suite):
    if suite == 'daily':
        with (Path(__file__).resolve().parent.parent / '2026-12-30-ssa/daily.csv').open() as f:
            expect = {r["case"]: Decimal(r["result"]) for r in csv.DictReader(f) if r["engine"] == "base"}
        folder = root / 'control'
        files = sorted(folder.glob("*.yu"))
        assert len(files) == 16
        return folder, [(p.stem, expect[p.stem]) for p in files]
    folder, pattern, count = {
        'main': ('cases', '*.out', 13),
        'short': ('short/cases', '*.out', 13),
        'stress': ('compare', 'hot-*.out', 12)
    }[suite]
    folder = root / folder
    expect = [(p.stem, Decimal(p.read_text().strip())) for p in sorted(folder.glob(pattern))]
    assert len(expect) == count
    return folder, expect


def measure(root, suite):
    assert len(os.sched_getaffinity(0)) == 1
    folder, inputs = cases(root, suite)
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow('case route engine session group first_ns median_ns median_cpu_ns total_ns'.split())
    for session in range(3):
        with ExitStack() as stack:
            jobs = {k: stack.enter_context(Popen([root / ('run-'+k)], cwd=folder,
                    text=True, stdin=PIPE, stdout=PIPE,
                    env=dict(os.environ, YUAMI_CACHE='off', YULANG_CACHE='off')))
                    for k in ('base', 'jit')}
            for p in jobs.values():
                assert p.stdout.readline() == "ready\n"
            for name, answer in (inputs if session % 2 == 0 else reversed(inputs)):
                routes = set()
                for p in jobs.values():
                    print(name, file=p.stdin, flush=True)
                    label, route, *_ = p.stdout.readline().split()
                    assert label == 'case'
                    routes.add(route)
                assert len(routes) == 1
                # 16 runs to warm the program, then six groups of 16.
                for group in range(-1, 6):
                    times = {k: [] for k in jobs}
                    for turn in range(4):
                        for k in (jobs if (session+turn) % 2 == 0 else reversed(jobs)):
                            p = jobs[k]
                            p.stdin.write("run\n"*4)
                            p.stdin.flush()
                            for _ in range(4):
                                wall, cpu, result = p.stdout.readline().strip().split(maxsplit=2)
                                assert Decimal(result) == answer, (name, k, answer, result)
                                times[k].append((int(wall), int(cpu)))
                    for k in jobs:
                        ns, cpu = zip(*times[k])
                        assert len(ns) == 16 and min(*ns, *cpu) > 0
                        writer.writerow([name, route, k, session, group, ns[0],
                                         median(ns), median(cpu), sum(ns)])
                for p in jobs.values():
                    print('end', file=p.stdin, flush=True)
                    assert p.stdout.readline() == 'done\n'
                sys.stdout.flush()
            for p in jobs.values():
                p.stdin.close()
                assert p.wait(timeout=20) == 0


def report(path):
    with path.open() as f:
        rows = list(csv.DictReader(f))
    names = sorted({r['case'] for r in rows})
    assert len(rows) == len(names)*2*3*7
    print("case old_ms new_ms speedup min_speedup max_speedup first_old_ms first_new_ms total_speedup cpu_speedup")
    ratios, totals, cold = [], [], []
    for name in names:
        def series(engine, column):
            result = []
            for session in range(3):
                entries = [r for r in rows if r['engine'] == engine and r['case'] == name
                           and int(r['session']) == session]
                assert [int(r['group']) for r in entries] == list(range(-1, 6))
                if column == 'total_ns':
                    t = sum(float(r[column]) for r in entries)
                elif column == 'first_ns':
                    t = int(entries[0][column])
                else:
                    t = median(float(r[column]) for r in entries[1:])
                result.append(t/1e6)
            return result
        x, y = [series(k, 'median_ns') for k in ('base', 'jit')]
        old, new = median(x), median(y)
        paired = [a/b for a, b in zip(x, y)]
        first = [median(series(k, 'first_ns')) for k in ('base', 'jit')]
        extra = [median(series('base', c))/median(series('jit', c))
                 for c in ('total_ns', 'median_cpu_ns')]
        ratios.append(paired)
        for dest, col in ((totals, 'total_ns'), (cold, 'first_ns')):
            dest.append([a/b for a, b in zip(series('base', col), series('jit', col))])
        print(name, *(round(t, 6) for t in
              (old, new, old/new, min(paired), max(paired), *first, *extra)))
    for name, data in (("session", ratios), ("total", totals), ("first", cold)):
        print(name + "_geomean_speedups", *(round(geometric_mean(xs), 6) for xs in zip(*data)))


if __name__ == "__main__":
    p = Path(sys.argv[1]).resolve()
    measure(p, sys.argv[2]) if p.is_dir() else report(p)

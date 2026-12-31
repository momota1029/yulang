"""Compare first executions on a single Linux CPU, without program warm-up."""
from contextlib import ExitStack
import csv
import os
from pathlib import Path
from statistics import geometric_mean, median
from subprocess import PIPE, Popen
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "2026-12-31-pair-traversals"))
from compare import cases

engines = ("base", "jit")
sessions = range(3)
samples = range(7)


def measure(root):
    assert len(os.sched_getaffinity(0)) == 1, "use taskset -c"
    folder = root / "cases"
    expected = {case: (folder / (case + ".out")).read_text() for case in cases}
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow("case session sample first base_ns jit_ns base_cpu_ns jit_cpu_ns".split())
    for session in sessions:
        with ExitStack() as stack:
            jobs = {k: stack.enter_context(Popen(
                [root / ("run-cold-" + k)], cwd=folder, stdin=PIPE, stdout=PIPE,
                text=True, env=dict(os.environ, YUAMI_CACHE="off", YULANG_CACHE="off")))
                for k in engines}
            for i, case in enumerate(cases if session % 2 == 0 else reversed(cases)):
                for sample in samples:
                    order = engines if (i + sample) % 2 == 0 else engines[::-1]
                    times = {k: request(jobs[k], "run", case, expected[case]) for k in order}
                    writer.writerow([case, session, sample, order[0],
                                     *(times[k][j] for j in (0, 1) for k in engines)])
                sys.stdout.flush()
            if session == sessions[-1]:
                for p in jobs.values():
                    for case in cases:
                        request(p, "check", case, expected[case])
            for p in jobs.values():
                p.stdin.close()
                assert p.wait(timeout=10) == 0


def request(p, mode, case, expected):
    print(mode, case, sep="\t", file=p.stdin, flush=True)
    wall, cpu, answer = p.stdout.readline().split("\t", 2)
    assert answer == expected, (case, answer, expected)
    times = int(wall), int(cpu)
    assert min(times) > 0 if mode == "run" else times == (0, 0)
    return times


def report(path):
    with path.open() as f:
        rows = list(csv.DictReader(f))
    assert len(rows) == len(cases) * len(sessions) * len(samples)
    print("case base_us jit_us speedup min_speedup max_speedup cpu_speedup")
    summary = []
    for case in cases:
        groups = [[r for r in rows if r["case"] == case and int(r["session"]) == session]
                  for session in sessions]
        for group in groups:
            assert [int(r["sample"]) for r in group] == list(samples)
            assert all(a["first"] != b["first"] for a, b in zip(group, group[1:]))

        def times(field):
            return [median(int(r[field]) for r in group) / 1000 for group in groups]

        base, jit = (times(k + "_ns") for k in engines)
        speed = [x / y for x, y in zip(base, jit)]
        cpu = [x / y for x, y in zip(times("base_cpu_ns"), times("jit_cpu_ns"))]
        summary.append(median(speed))
        print(case, *(round(x, 6) for x in (median(base), median(jit), median(speed),
                                            min(speed), max(speed), median(cpu))))
    print("geomean_speedup", round(geometric_mean(summary), 6))


if __name__ == "__main__":
    path = Path(sys.argv[1]).resolve()
    measure(path) if path.is_dir() else report(path)

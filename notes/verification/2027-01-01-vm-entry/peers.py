"""Compare checked VM folds with the same two loops in Python and Node."""
from contextlib import ExitStack
import csv
import os
from pathlib import Path
from statistics import median
from subprocess import PIPE, Popen
import sys
from time import perf_counter_ns


def compute(n):
    total = 0
    for j in range(1, 513):
        t = 7
        for i in range(j, j+n):
            t += i*2+1
        total += t
    return total


def compare(root):
    assert len(os.sched_getaffinity(0)) == 1
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow("n session group engine median_ns".split())
    files = sorted((root / "sizes").glob("*.yu"))
    assert len(files) == 11
    for session in range(3):
        with ExitStack() as stack:
            def job(*cmd):
                return stack.enter_context(Popen(cmd, text=True, stdin=PIPE, stdout=PIPE))
            engines = {"jit": job(root / "run-jit"), "plain": job(root / "plain/run-jit")}
            for p in engines.values():
                assert p.stdout.readline() == "ready\n"
            node = job("node", Path(__file__).with_name("reference.mjs"))
            for path in (reversed(files) if session % 2 else files):
                n = int(path.stem[1:])
                answer = int(path.with_suffix(".out").read_text())
                for p in engines.values():
                    print(path, file=p.stdin, flush=True)
                    assert p.stdout.readline() == "case\tregisters\n"
                for group in range(-1, 6):
                    samples = {k: [] for k in (*engines, "node", "python")}
                    for turn in range(4):
                        order = list(samples)
                        k = (session + turn + group) % len(order)
                        for name in order[k:] + order[:k]:
                            if name == "python":
                                for _ in range(4):
                                    start = perf_counter_ns()
                                    result = compute(n)
                                    samples[name].append(perf_counter_ns() - start)
                                    assert result == answer
                            else:
                                p = node if name == "node" else engines[name]
                                p.stdin.write((f"{n}\n" if name == "node" else "run\n")*4)
                                p.stdin.flush()
                                for _ in range(4):
                                    elapsed, *_, result = p.stdout.readline().split()
                                    assert int(result) == answer
                                    samples[name].append(int(elapsed))
                    for name, times in samples.items():
                        assert len(times) == 16 and min(times) > 0
                        writer.writerow([n, session, group, name, median(times)])
                for p in engines.values():
                    print("end", file=p.stdin, flush=True)
                    assert p.stdout.readline() == "done\n"
            for p in (*engines.values(), node):
                p.stdin.close()
                assert p.wait(timeout=10) == 0


def report(path):
    with path.open() as f:
        rows = list(csv.DictReader(f))
    assert len(rows) == 11*3*7*4
    print("n", "engine", "median_us", "min_us", "max_us", sep="\t")
    for n in sorted({int(row["n"]) for row in rows}):
        for name in ("plain", "jit", "python", "node"):
            sessions = []
            for i in range(3):
                times = [float(row["median_ns"]) for row in rows if int(row["n"]) == n
                         and row["engine"] == name and int(row["session"]) == i and int(row["group"]) >= 0]
                assert len(times) == 6
                sessions.append(median(times)/1000)
            print(n, name, *(f"{v:.3f}" for v in (median(sessions), min(sessions), max(sessions))), sep="\t")


if not __debug__:
    raise ValueError("enable assertions")
root = Path(sys.argv[1]).resolve()
compare(root) if root.is_dir() else report(root)

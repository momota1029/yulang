"""Vary only the scheduling of old and new JIT-enabled drivers on one core."""
from contextlib import ExitStack
from pathlib import Path
from statistics import median
from subprocess import Popen, PIPE
import os
import sys

root = Path(sys.argv[1]).resolve()
assert len(os.sched_getaffinity(0)) == 1
names = ["wide/resume16384", "powers/fib16384", "powers/period257", "cases/b_eff_double64"]
modes = ("alternating", "grouped")
trials = list(range(-4, 9))
print("case", "mode", "session", "engine", "median_ns", *trials, sep="\t")
with ExitStack() as stack:
    jobs = {k: stack.enter_context(Popen([root / v / "run-base"], cwd=root,
            text=True, stdin=PIPE, stdout=PIPE,
            env=dict(os.environ, YUAMI_CACHE="off", YULANG_CACHE="off")))
            for k, v in (("old", "before"), ("new", "latest"))}
    for p in jobs.values():
        assert p.stdout.readline() == "ready\n"
    for name in names:
        answer = (root / name).with_suffix(".out").read_text().strip()
        for p in jobs.values():
            print(root / name, file=p.stdin, flush=True)
            assert p.stdout.readline().split() == ["case", "registers"]
        for session in range(3):
            order = list(jobs)[::1 if session % 2 == 0 else -1]
            for mode in (modes if session % 2 == 0 else reversed(modes)):
                if mode == "alternating":
                    queue = [k for i in trials for k in (order if i % 2 == 0 else reversed(order))]
                else:
                    queue = [k for k in order for _ in trials]
                samples = {k: [] for k in jobs}
                for k in queue:
                    p = jobs[k]
                    print("run", file=p.stdin, flush=True)
                    wall, cpu, result = p.stdout.readline().split()
                    assert result == answer and int(cpu) > 0 and int(wall) > 0
                    samples[k].append(int(wall))
                for k, times in samples.items():
                    print(name, mode, session, k, median(times[4:]), *times, sep="\t")
        for p in jobs.values():
            print("end", file=p.stdin, flush=True)
            assert p.stdout.readline() == "done\n"
    for p in jobs.values():
        p.stdin.close()
        assert p.wait(timeout=20) == 0

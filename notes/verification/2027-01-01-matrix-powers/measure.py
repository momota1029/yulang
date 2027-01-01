"""Fresh VMs on compiled inputs. Verify each answer outside the timer."""
from contextlib import ExitStack
import csv
from decimal import Decimal
import os
from pathlib import Path
from statistics import median
from subprocess import Popen, PIPE
import sys

root = Path(sys.argv[1]).resolve()
mode, reverse = sys.argv[2], int(sys.argv[3])
versions = {"plain": ("after", "normal"), "jit": ("before", "latest")}[mode]
assert len(os.sched_getaffinity(0)) == 1
notes = Path(__file__).resolve().parents[1]
with (notes / "2026-12-30-ssa/daily.csv").open() as f:
    daily = {r["case"]: Decimal(r["result"]) for r in csv.DictReader(f) if r["engine"] == "base"}
cases = [p for p in sorted((root / "powers").glob("*.yu")) if not p.stem.startswith("digits")]
cases += [root / "cases" / (s+".yu") for s in
          ("b_plain_double64", "b_plain_double4096", "b_eff_double64")]
cases += sorted((root / "inputs/control").glob("*.yu"))
assert len(cases) == 34
writer = csv.writer(sys.stdout, lineterminator="\n")
writer.writerow("case engine session route first_ns median_ns median_cpu_ns min_ns max_ns".split())
for session in range(3):
    with ExitStack() as stack:
        jobs = {k: stack.enter_context(Popen([root / v / "run-base"], cwd=root,
                text=True, stdin=PIPE, stdout=PIPE,
                env=dict(os.environ, YUAMI_CACHE="off", YULANG_CACHE="off")))
                for k, v in zip(("old", "new"), versions)}
        for p in jobs.values():
            assert p.stdout.readline() == "ready\n"
        queue = cases[::(-1 if (session+reverse) % 2 else 1)]
        if session == 0:
            queue.append(root / "large/fib1000000.yu")
        for path in queue:
            name = path.stem
            engines = ["new"] if name == "fib1000000" else list(jobs)
            answer = daily[name] if path.parent.name == "control" else Decimal(path.with_suffix(".out").read_text().strip())
            routes = set()
            for k in engines:
                p = jobs[k]
                print(path.with_suffix(""), file=p.stdin, flush=True)
                label, route = p.stdout.readline().split()
                assert label == "case"
                routes.add(route)
            assert len(routes) == 1
            times = {k: [] for k in engines}
            for turn in range(-4, 9):
                for k in (engines if (session+turn+reverse) % 2 == 0 else reversed(engines)):
                    p = jobs[k]
                    print("run", file=p.stdin, flush=True)
                    wall, cpu, result = p.stdout.readline().strip().split(maxsplit=2)
                    assert Decimal(result) == answer, (name, k, answer, result)
                    times[k].append((int(wall), int(cpu)))
            for k in engines:
                p = jobs[k]
                print("end", file=p.stdin, flush=True)
                assert p.stdout.readline() == "done\n"
                ns, cpu = zip(*times[k][4:])
                assert min(*ns, *cpu) > 0
                writer.writerow((name, k, session, route, times[k][0][0],
                                 median(ns), median(cpu), min(ns), max(ns)))
            sys.stdout.flush()
        for p in jobs.values():
            p.stdin.close()
            assert p.wait(timeout=20) == 0

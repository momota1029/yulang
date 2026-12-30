"""Full cost of new VMs, including first use of each tier. Separate processes per case."""
from collections import defaultdict
import csv
import os
from pathlib import Path
import random
from statistics import median
import subprocess
import sys

here = Path(__file__).resolve().parent
rivals = here.parent/"2026-12-30-ssa-plan-reuse"
hot = {"reply", "product", "stop"}
extra = {"Node", "Python"}
fields = ("trial ns answer compile_ns plans reused steps requests stops rollbacks "
          "native builds hits build_ns").split()
rounds = 6


def invocations(engine):
    return 36 if engine in extra else 16


def measure(p, engine):
    n = invocations(engine)
    if engine == "Python":
        cmd = [sys.executable, "-B", rivals/"rivals.py", p.stem, str(n)]
    elif engine == "Node":
        cmd = ["node", rivals/"rivals.js", p.stem, str(n)]
    else:
        cmd = [p.parent.parent/("bench-"+engine), p, str(n)]
    lines = subprocess.check_output(cmd, timeout=90, text=True,
            env=dict(os.environ, YUAMI_CACHE="off", YULANG_CACHE="off")).splitlines()
    assert len(lines) == n
    for trial, line in enumerate(lines):
        values = list(map(int, line.split()))
        if engine in extra:
            values = [trial, *values, *([0]*(len(fields)-3))]
        assert len(values) == len(fields) and values[0] == trial
        yield values


def path(case, engine, values):
    trial, ns, answer, compile_ns, plans, reused, steps, req, stops, failed, native, builds, hits, gen = values
    assert ns > 0 and failed == 0
    if engine in extra or engine.startswith("base-"):
        assert not any(values[4:])
        return
    calls, active, sends, cuts = {
        "single": (1, 64, 64, 0),
        "stop": (1024, 16896, 16896, 1024),
        "reply": (1024, 65536, 65536, 0),
        "product": (1024, 65536, 0, 0),
        "early": (512, 1024, 1024, 512),
        "first_65536_0_0": (1, 1, 1, 1),
        "first_2048_1023_1": (1, 1024, 1024, 1),
        "first_65536_32768_0": (1, 32769, 32769, 1),
        "mixed_65536": (1, 65536, 131072, 0),
        "computed_65536": (1, 65536, 0, 0),
    }[case]
    assert (steps, req, stops) == (active, sends, cuts), (case, engine, values)
    assert plans == int(trial == 0) and plans+reused == calls
    assert bool(gen) == bool(builds) and gen <= ns
    expected = (0, 0, 0)
    if engine == "new-jit":
        if case in hot:
            # Count only completed iterations. The call that crosses
            # the threshold finishes on the original tier.
            done = [31-j%32 if case == "stop" else 64 for j in range(calls)]
            work = trial*sum(done)
            for i, part in enumerate(done):
                if work >= 32768:
                    first = int(trial == 32768 // sum(done))
                    visits = sum(done[i:]) + (calls-i if cuts else 0)
                    expected = (visits, first, calls-i-first)
                    break
                work += part
        elif active >= 32768:
            prefix = 2048 if cuts and not trial else 0
            expected = (active-prefix, int(not trial), int(bool(trial)))
    assert (native, builds, hits) == expected, (case, engine, values, expected)


def run(root):
    assert len(os.sched_getaffinity(0)) == 1
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(["case", "engine", "pair", *fields])
    cases = sorted((root/"matrix").glob("*.yu"))
    assert len(cases) == 10
    order = random.Random(249)
    for pair in range(rounds):
        order.shuffle(cases)
        for p in cases:
            expected = int(p.with_suffix(".out").read_text())
            engines = ["base-plain", "new-plain", "base-jit", "new-jit"]
            if p.stem in hot:
                engines = ["base-plain", "new-plain", "base-jit", "prior", "new-jit", "Python", "Node"]
            if pair % 2:
                engines.reverse()
            for engine in engines:
                for values in measure(p, engine):
                    assert values[2] == expected, (p.name, engine, values)
                    path(p.stem, engine, values)
                    out.writerow([p.stem, engine, pair, *values])
                sys.stdout.flush()


def report(p):
    rows = defaultdict(lambda: defaultdict(list))
    answers = defaultdict(set)
    with p.open() as f:
        for r in csv.DictReader(f):
            case, engine = r["case"], r["engine"]
            values = [int(r[k]) for k in fields]
            answers[case].add(values[2])
            path(case, engine, values)
            rows[case, engine][int(r["pair"])].append(dict(zip(fields, values)))
    assert len(rows) == 49 and all(len(v) == 1 for v in answers.values())
    print("case engine cold_ms min max warm_ms min max build_ms result")
    for (case, engine), groups in sorted(rows.items()):
        assert len(groups) == rounds
        cold, warm, cost = [], [], []
        for group in groups.values():
            assert [x["trial"] for x in group] == list(range(invocations(engine)))
            cold.append(group[0]["ns"])
            warm.append(median(x["ns"] for x in group[len(group)//2:]))
            cost.append(sum(x["build_ns"] for x in group))
        def stats(ns):
            return [round(f(ns)/1e6, 6) for f in (median, min, max)]
        print(case, engine, *stats(cold), *stats(warm), round(median(cost)/1e6, 6), group[0]["answer"])


if __name__ == "__main__":
    p = Path(sys.argv[1]).resolve()
    run(p) if p.is_dir() else report(p)

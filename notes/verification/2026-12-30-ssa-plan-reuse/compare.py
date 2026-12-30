"""Compare matched processes, checking result, request counts and both caches."""
from collections import defaultdict
import csv
import os
from pathlib import Path
import random
from statistics import median
import subprocess
import sys

short = {"stop": (16896, 16896, 1024), "reply": (65536, 65536, 0),
         "product": (65536, 0, 0)}
other = {"Python", "Node"}
rounds = 6
fields = ("trial ns answer compile_ns builds hits build_ns code_bytes "
          "lowerings reuses steps requests stops native rollbacks").split()


def trials(case, engine):
    if engine in other:
        return 36
    return 16 if case in short or case.startswith("first_") else 8


def invoke(root, engine, src):
    here = Path(__file__).resolve().parent
    n = trials(src.stem, engine)
    if engine == "Python":
        cmd = [sys.executable, "-B", here / "rivals.py", src.stem, str(n)]
    elif engine == "Node":
        cmd = ["node", here / "rivals.js", src.stem, str(n)]
    else:
        cmd = [root / ("bench-" + engine), src, str(n)]
    lines = subprocess.check_output(cmd, text=True, timeout=60,
        env=dict(os.environ, YUAMI_CACHE="off", YULANG_CACHE="off")).splitlines()
    assert len(lines) == n
    for trial, line in enumerate(lines):
        row = list(map(int, line.split()))
        if engine in other:
            assert len(row) == 2
            row = [trial, *row, *([0] * (len(fields)-3))]
        assert len(row) == len(fields) and row[0] == trial
        yield row


def check(case, engine, values):
    (trial, ns, answer, compile_ns, builds, hits, build_ns, size,
     lowerings, reuses, steps, req, stops, native, failures) = values
    assert ns > 0 and failures == 0
    if engine in other:
        assert case in short
        return
    assert compile_ns > 0
    calls = 1
    prefix = 2048
    if case in short:
        calls = 1024
        assert (steps, req, stops) == short[case]
    elif case == "batch_65536":
        calls = 12
        assert steps == req == sum(32769-j for j in range(calls)) and stops == calls
    elif case in ("computed_65536", "branch_65536", "mixed_65536"):
        assert steps == 65536 and stops == 0
        assert req == {"branch_65536": 65536, "mixed_65536": 131072, "computed_65536": 0}[case]
        prefix = 0
    if engine.startswith("new-"):
        assert lowerings == int(trial == 0) and reuses == calls-lowerings, (case, engine, values)
    else:
        assert lowerings == reuses == 0  # Absent on the comparison revision.
    eligible = (engine.endswith("-jit") and case not in short and
                int(case.split("_")[1]) >= 32768 and steps > prefix)
    assert builds == int(eligible and trial == 0)
    assert hits == (calls - builds if eligible else 0)
    assert bool(build_ns) == bool(size) == bool(builds)
    assert build_ns <= ns
    assert native == (steps-prefix*builds if eligible else 0), (case, engine, values)


def run(root):
    assert len(os.sched_getaffinity(0)) == 1
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(["case", "engine", "pair", *fields])
    cases = sorted((root / "compare").glob("*.yu"))
    order = random.Random(248)
    for pair in range(rounds):
        order.shuffle(cases)
        for p in cases:
            expected = int(p.with_suffix(".out").read_text())
            engines = ["base-plain", "new-plain", "base-jit", "new-jit"]
            if p.stem in short:
                engines.extend(["Python", "Node"])
            if pair % 2:
                engines.reverse()
            for engine in engines:
                for values in invoke(root, engine, p):
                    assert values[2] == expected, (p.name, engine, values)
                    count = root / "timed" / p.with_suffix(".counts").name
                    if count.exists() and engine not in other:
                        assert list(map(int, count.read_text().split())) == values[-5:-2]
                    check(p.stem, engine, values)
                    out.writerow([p.stem, engine, pair, *values])
                sys.stdout.flush()


def report(path):
    data = defaultdict(lambda: defaultdict(list))
    with path.open() as file:
        for r in csv.DictReader(file):
            vals = [int(r[k]) for k in fields]
            check(r["case"], r["engine"], vals)
            data[r["case"], r["engine"]][int(r["pair"])].append(dict(zip(fields, vals)))
    print("case engine pairs first_ms min max warm_ms min max result")
    assert len(data) == 66
    for (case, engine), pairs in sorted(data.items()):
        cold, warm, answers = [], [], set()
        assert len(pairs) == rounds
        for rows in pairs.values():
            assert len(rows) == trials(case, engine)
            assert [r["trial"] for r in rows] == list(range(len(rows)))
            cold.append(rows[0]["ns"])
            warm.append(median(r["ns"] for r in rows[len(rows)//2:]))
            answers.update(r["answer"] for r in rows)
        answer, = answers
        def stats(ns):
            return [round(f(ns)/1e6, 6) for f in (median, min, max)]
        print(case, engine, rounds, *stats(cold), *stats(warm), answer)


if __name__ == "__main__":
    p = Path(sys.argv[1]).resolve()
    run(p) if p.is_dir() else report(p)

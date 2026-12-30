"""Compare the first and subsequent executions. Check every outcome and path."""
from collections import defaultdict
import csv
import os
from pathlib import Path
import random
from statistics import median
import subprocess
import sys


hot = {
    "first_65536_32768_0": "first",
    "reply_65536_65535": "reply",
    "skip_65536_49152": "skip",
}
rounds = 6
fields = ("trial ns answer compile_ns builds hits build_ns code_bytes "
          "steps requests stops native rollbacks").split()


def invoke(root, engine, src, n):
    here = Path(__file__).resolve().parent
    previous = here.parent / "2026-12-30-affine-handlers"
    if engine == "Python":
        cmd = [sys.executable, "-B", previous / "rivals.py", hot[src.stem]]
    elif engine == "Node":
        cmd = ["node", previous / "rivals.js", hot[src.stem]]
    else:
        cmd = [root / ("bench-" + engine), src, str(n)]
    lines = subprocess.check_output(cmd, text=True, timeout=60,
        env=dict(os.environ, YUAMI_CACHE="off", YULANG_CACHE="off")).splitlines()
    assert len(lines) == n
    for trial, line in enumerate(lines):
        row = list(map(int, line.split()))
        if engine in ("Node", "Python"):
            assert len(row) == 2
            row = [trial, *row, *([0] * (len(fields)-3))]
        assert len(row) == len(fields) and row[0] == trial
        yield row


def check(row):
    case, engine, pair = row[:3]
    trial, ns, answer, compile_ns, builds, hits, build_ns, size, steps, req, stops, native, failures = row[3:]
    assert ns > 0 and failures == 0
    if engine in ("Python", "Node"):
        return
    assert compile_ns > 0
    calls = 1
    if case == "batch_65536":
        assert steps == req == sum(32769-j for j in range(12)) and stops == 12
        calls = 12
        prefix = 2048 * (calls if engine == "base" else 1)
    elif case in ("computed_65536", "branch_65536", "mixed_65536"):
        assert steps == 65536 and stops == 0
        assert req == {"branch_65536": 65536, "mixed_65536": 131072, "computed_65536": 0}[case]
        prefix = 0
    else:
        prefix = 2048
    eligible = int(case.split("_")[1]) >= 32768 and steps > prefix
    if engine == "new":
        assert builds == int(eligible and trial == 0)
        assert hits == (calls - builds if eligible else 0)
        assert bool(build_ns) == bool(size) == bool(builds)
        assert build_ns <= ns
        if hits and not builds:
            prefix = 0
    assert native == (steps-prefix if eligible else 0), row


def run(root):
    assert len(os.sched_getaffinity(0)) == 1
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(["case", "engine", "pair", *fields])
    cases = sorted((root / "compare").glob("*.yu"))
    order = random.Random(247)
    for pair in range(rounds):
        order.shuffle(cases)
        for p in cases:
            expected = int(p.with_suffix(".out").read_text())
            engines = ["base", "new"]
            if p.stem in hot:
                engines.extend(["Python", "Node"])
            if pair % 2:
                engines.reverse()
            for engine in engines:
                n = 72 if p.stem in hot else 8
                for values in invoke(root, engine, p, n):
                    assert values[2] == expected, (p.name, engine, values)
                    count = root / "timed" / p.with_suffix(".counts").name
                    if count.exists() and engine in ("base", "new"):
                        assert list(map(int, count.read_text().split())) == values[-5:-2]
                    row = [p.stem, engine, pair, *values]
                    check(row)
                    out.writerow(row)
                sys.stdout.flush()


def report(path):
    data = defaultdict(lambda: defaultdict(list))
    with path.open() as file:
        for r in csv.DictReader(file):
            vals = [int(r[k]) for k in fields]
            check([r["case"], r["engine"], int(r["pair"]), *vals])
            data[r["case"],r["engine"]][int(r["pair"])].append(dict(zip(fields, vals)))
    print("case engine pairs first_ms min max build_ms body_bytes warm_ms min max result")
    assert len(data) == 30
    for (case, engine), pairs in sorted(data.items()):
        cold, warm, build, sizes, answers = [], [], [], set(), set()
        assert len(pairs) == rounds
        for rows in pairs.values():
            assert len(rows) == (72 if case in hot else 8)
            assert [r["trial"] for r in rows] == list(range(len(rows)))
            cold.append(rows[0]["ns"])
            build.append(rows[0]["build_ns"])
            sizes.add(rows[0]["code_bytes"])
            warm.append(median(r["ns"] for r in rows[48 if case in hot else 2:]))
            answers.update(r["answer"] for r in rows)
        size, = sizes
        answer, = answers
        def stats(ns):
            return [round(f(ns)/1e6, 6) for f in (median, min, max)]
        print(case, engine, rounds, *stats(cold), round(median(build)/1e6, 6), size, *stats(warm), answer)


if __name__ == "__main__":
    p = Path(sys.argv[1]).resolve()
    run(p) if p.is_dir() else report(p)

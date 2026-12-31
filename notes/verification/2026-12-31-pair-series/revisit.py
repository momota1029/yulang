"""Separate the extra cost of revisiting pairs from the first traversal."""
import csv
from contextlib import ExitStack
from pathlib import Path
import os
from statistics import median
from subprocess import PIPE, Popen
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "2026-12-31-first-traversal"))
from cold import sessions, samples, request

engines = ("base", "compact", "jit")
cases = ("linear", "mod")


def prepare(root):
    folder = root / "revisit"
    folder.mkdir()
    for name in cases:
        fn = (lambda i: i) if name == "linear" else (lambda i: i * 233 % 1021)
        rows = [(fn(i), i + 1) for i in range(4096)]
        for tag, origin in [(1, "scan"), (3, "repeat")]:
            src = (root / "cases" / (origin + ".yu")).read_text()
            if name == "linear":
                src = src.replace("std::int::mod (i*233) 1021", "i")
            total = sum(x+y for x, y in rows)
            if tag == 3:
                total = 2 * total + sum(x*y for x, y in rows)
            (folder / f"{name}{tag}.yu").write_text(src)
            (folder / f"{name}{tag}.out").write_text(f"{total}\n")
    return folder


def measure(root):
    assert len(os.sched_getaffinity(0)) == 1
    folder = prepare(root)
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("session", "sample", "case", "passes", *engines))
    for s in sessions:
        with ExitStack() as stack:
            jobs = {k: stack.enter_context(Popen(
                [root / ("run-cold-" + k)], stdin=PIPE, stdout=PIPE,
                text=True, cwd=folder)) for k in engines}
            for j in samples:
                for i, case in enumerate(cases):
                    for n in ([1, 3] if (s+j) % 2 else [3, 1]):
                        key = case + str(n)
                        expected = (folder / (key + ".out")).read_text()
                        start = (s + j + i) % 3
                        order = engines if j // 3 % 2 else engines[::-1]
                        times = {k: request(jobs[k], "run", key, expected)[0]
                                 for k in order[start:]+order[:start]}
                        writer.writerow((s, j, case, n, *(times[k] for k in engines)))
            for p in jobs.values():
                if s == sessions[-1]:
                    for f in folder.glob("*.out"):
                        request(p, "check", f.stem, f.read_text())
                p.stdin.close()
                assert p.wait(timeout=10) == 0


def report(path):
    with path.open() as f:
        data = list(csv.DictReader(f))
    assert len(data) == 2 * len(cases) * len(samples) * len(sessions)
    print("case build passes median_us min_us max_us")
    for name in cases:
        for build in engines:
            times = {k: [] for k in ("one", "three", "delta")}
            for s in sessions:
                for kind, n in [("one", 1), ("three", 3)]:
                    rows = [r for r in data if int(r["session"]) == s and
                            r["case"] == name and int(r["passes"]) == n]
                    assert [int(r["sample"]) for r in rows] == list(samples)
                    times[kind].append(median(int(r[build]) for r in rows) / 1000)
                times["delta"].append(times["three"][-1]-times["one"][-1])
            for k, a in times.items():
                print(name, build, k, *(round(f(a), 3) for f in (median, min, max)))


if __name__ == "__main__":
    p = Path(sys.argv[1]).resolve()
    measure(p) if p.is_dir() else report(p)

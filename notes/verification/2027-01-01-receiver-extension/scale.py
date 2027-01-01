"""Measure 13 more inputs using the same two preloaded worker programs."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

tree = Path(sys.argv[1]).resolve()
cpu, = os.sched_getaffinity(0)
order = list(dict.fromkeys(json.loads(line)["case"] for line in
                           (tree / "paired.jsonl").read_text().splitlines()))
assert len(order) == 21 and order[7] == "algebra" and order[19] == "strings2"
work = tree / "scale"
work.mkdir(exist_ok=True)
cases = ["string001"] + [f"{kind}{n:03}" for kind in ("string", "float", "fan")
                         for n in (4, 16, 32, 64)]
for name, case in zip(order[7:20], cases, strict=True):
    shutil.copyfile(tree / "probes" / f"{case}.yu", work / f"{name}.yu")

workers = []
try:
    for side in ["old", "new"]:
        workers.append(subprocess.Popen(
            [tree / f"time-{side}"], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
            env=dict(os.environ, YUAMI_WORKLOAD=str(work)), text=True))
        assert workers[-1].stdout.readline().strip() == "ready"
    for sample in range(4):
        for i, case in enumerate(cases, 7):
            # The two programs alternate in each group of four checks.
            totals = [[0, 0], [0, 0]]
            for chunk in range(8):
                for turn in range(2):
                    side = (sample + i + chunk + turn) % 2
                    w = workers[side]
                    print(i, 4, file=w.stdin, flush=True)
                    total, entry = map(int, w.stdout.readline().split())
                    assert 0 < entry <= total
                    totals[side][0] += total
                    totals[side][1] += entry
            for build, (total, entry) in zip(["baseline", "candidate"], totals):
                print(json.dumps(dict(sample=sample, case=case, build=build,
                                      count=32, cpu_ns=total, entry_ns=entry, cpu=cpu)))
    for w in workers:
        w.stdin.close()
        assert w.wait() == 0
finally:
    for w in workers:
        if w.poll() is None:
            w.kill()
            w.wait()

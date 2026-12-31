"""Read the cold harness with its CPU clock replaced by RUSAGE_THREAD faults."""
from pathlib import Path
import os
import sys
from contextlib import ExitStack
import csv
from subprocess import PIPE, Popen
from statistics import median

root = Path(sys.argv[1]).resolve()
if root.is_dir():
    with ExitStack() as stack:
        jobs = [stack.enter_context(Popen([root / ("run-cold-" + k)], text=True,
                env=dict(os.environ, LD_PRELOAD=str(root / "minor.so")),
                cwd=root / "cases", stdin=PIPE, stdout=PIPE)) for k in ("base", "jit")]
        print("case,i,base_ns,base_minor,jit_ns,jit_minor")
        for path in sorted((root / "cases").glob("*.yu")):
            for i in range(7):
                data = {}
                for j in ((0,1) if i%2 else (1,0)):
                    p = jobs[j]
                    print("run", path.stem, sep="\t", file=p.stdin, flush=True)
                    ns, faults, answer = p.stdout.readline().split("\t")
                    assert answer == path.with_suffix(".out").read_text()
                    data[j] = [ns,faults]
                print(path.stem, i, *data[0], *data[1], sep=",")
        for p in jobs:
            p.stdin.close()
            assert p.wait(timeout=10) == 0
else:
    rows = list(csv.DictReader(root.open()))
    assert len(rows) == 84
    print("case build median_us min_us max_us median_minor min_minor max_minor")
    for case in sorted({r["case"] for r in rows}):
        for k in ("base", "jit"):
            group = [r for r in rows if r["case"] == case]
            assert [int(r["i"]) for r in group] == list(range(7))
            wall = [int(r[k+"_ns"])/1000 for r in group]
            minor = [int(r[k+"_minor"]) for r in group]
            print(case,k,*(f(a) for a in (wall,minor) for f in (median,min,max)))

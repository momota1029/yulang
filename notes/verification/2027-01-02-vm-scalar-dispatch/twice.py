"""Alternate the binaries. Each restored program provides two observations."""
from contextlib import ExitStack
from pathlib import Path
import csv
import os
import subprocess
import sys

d = Path(sys.argv[1]).resolve()
os.sched_setaffinity(0, {int(os.environ.get("CPU", "8"))})
os.environ.update(YUMARK_FONTS=str(d / "fonts"), SOURCE_DATE_EPOCH="1800000000")
for k in ("YUAMI_CACHE", "YULANG_CACHE", "YUMARK_BODY_FONTS", "YUAMI_STANDARD_HEADERS"):
    os.environ.pop(k, None)
rows = csv.writer(sys.stdout, lineterminator="\n")
rows.writerow("case engine trial version calls wall_ns digest".split())
for doc in ("math", "paper"):
    expected = None
    with ExitStack() as scope:
        procs = {}
        for v in sys.argv[3:]:
            cache = d / f"twice-{doc}-{v}"
            cache.mkdir(mode=0o700, exist_ok=True)
            os.environ["XDG_CACHE_HOME"] = str(cache)
            proc = scope.enter_context(subprocess.Popen([d / ("twice-" + v),
                d / "input" / doc / "article.yu"], stdin=subprocess.PIPE,
                stdout=subprocess.PIPE, text=True))
            assert proc.stdout.readline().strip() == "ready writer"
            procs[v] = proc
        for trial in range(int(sys.argv[2]) + 1):
            for v in list(procs)[::1 if trial % 2 == 0 else -1]:
                proc = procs[v]
                print(2, file=proc.stdin, flush=True)
                for stage in ["first", "second"]:
                    ns, digest = proc.stdout.readline().split()
                    if expected is None:
                        expected = digest
                    assert digest == expected
                    rows.writerow([doc, stage, trial, v, 1, ns, digest])
                sys.stdout.flush()
    assert all(p.returncode == 0 for p in procs.values())
    assert not any(d.glob("twice-*/**/*.yuc"))

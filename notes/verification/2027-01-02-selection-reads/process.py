"""Compare document generation with per-request process CPU time on Linux."""
import csv
import ctypes
from contextlib import ExitStack
import os
from pathlib import Path
import subprocess
import sys
from time import clock_gettime_ns

libc = ctypes.CDLL(None)
d = Path(sys.argv[1]).resolve()
assert len(os.sched_getaffinity(0)) == 1
os.environ.update(YUMARK_FONTS=str(d / "fonts"), SOURCE_DATE_EPOCH="1800000000")
w = csv.writer(sys.stdout, lineterminator="\n")
w.writerow("case engine trial version calls wall_ns cpu_ns digest".split())
for case, path, n, trials in (("math", "input/math", 1, 128), ("paper", "input/paper", 2, 128),
                              ("equations", "large/math", 1, 32), ("paragraphs", "large/long", 1, 32)):
    with ExitStack() as stack:
        workers = {}
        expected = None
        for version in sys.argv[2:]:
            cache = d / ("empty-" + case + "-" + version)
            cache.mkdir(mode=0o700, exist_ok=True)
            os.environ["XDG_CACHE_HOME"] = str(cache)
            if trials == 32:
                os.environ.update(YUAMI_CACHE="off", YULANG_CACHE="off")
            p = stack.enter_context(subprocess.Popen(
                [d / ("worker-" + version), d / path / "article.yu"],
                stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True))
            assert p.stdout.readline().split() == ["ready", "writer"]
            clock = ctypes.c_int()
            assert libc.clock_getcpuclockid(p.pid, ctypes.byref(clock)) == 0
            workers[version] = p, clock.value
        for i in range(trials + 1):
            for version in list(workers)[::1 if i % 2 == 0 else -1]:
                p, clock = workers[version]
                start = clock_gettime_ns(clock)
                print(n, file=p.stdin, flush=True)
                elapsed, digest = p.stdout.readline().split()
                cpu = clock_gettime_ns(clock) - start
                assert cpu > 0 and expected in (None, digest)
                expected = digest
                w.writerow([case, "writer", i, version, n, elapsed, cpu, digest])
                sys.stdout.flush()
    assert all(p.returncode == 0 for p, _ in workers.values())
    assert not any(d.glob("empty-*/**/*.yuc"))

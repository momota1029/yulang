"""Run three alternating pairs from the repository root, on one logical CPU."""
import os
import re
import resource
import subprocess
import sys
import time

old, new = sys.argv[1:]
source = "notes/verification/2026-12-30-embedded-headers/report.yu"
environment = dict(os.environ, YUAMI_CACHE="off")


def cpu_time():
    stats = resource.getrusage(resource.RUSAGE_CHILDREN)
    return stats.ru_utime + stats.ru_stime


print("pair", "variant", "wall_ms", "cpu_ms", "waves", "ports", "calls", "patterns", sep="\t")
order = [("old", old), ("new", new)]
for i in range(1, 4):
    for variant, cli in order:
        before = cpu_time()
        start = time.monotonic()
        result = subprocess.run([cli, "check", source], capture_output=True,
                                env=environment, timeout=65, check=True)
        wall = (time.monotonic() - start) * 1000
        cpu = (cpu_time() - before) * 1000
        logs = result.stderr.splitlines()
        pattern = rb"waves (\d+) ports (\d+) calls (\d+) patterns (\d+)"
        counts = [re.fullmatch(pattern, line) for line in logs]
        if not counts or not all(counts) or result.stdout:
            raise RuntimeError(result)
        totals = [sum(int(match[j]) for match in counts) for j in range(1, 5)]
        print(i, variant, f"{wall:.3f}", f"{cpu:.3f}", *totals, sep="\t", flush=True)
    order.reverse()

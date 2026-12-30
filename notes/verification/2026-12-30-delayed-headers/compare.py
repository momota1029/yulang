"""Fresh CLI checks. Run once after a diagnostic warm-up of the earlier binary."""
import os
from pathlib import Path
import resource
import subprocess
import sys
import time


def children_ns():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return round((usage.ru_utime + usage.ru_stime) * 1_000_000_000)


before, after = sys.argv[1:]
source = Path(__file__).parent.parent / "2026-12-30-embedded-headers" / "report.yu"
environment = dict(os.environ, YUAMI_CACHE="off")
variants = [("delayed", after), ("headers", before)]
print("pair\torder\tvariant\twall_us\tcpu_us")
for pair in range(4):
    for order, (name, cli) in enumerate(variants if pair else variants[:1]):
        cpu_start = children_ns()
        start = time.perf_counter_ns()
        result = subprocess.run(
            [cli, "check", source], capture_output=True, env=environment,
            timeout=60, check=True,
        )
        elapsed = time.perf_counter_ns() - start
        cpu = children_ns() - cpu_start
        if result.stdout or result.stderr:
            raise RuntimeError(result)
        print(pair, order, name, elapsed // 1_000, cpu // 1_000, sep="\t", flush=True)
    if pair:
        variants.reverse()

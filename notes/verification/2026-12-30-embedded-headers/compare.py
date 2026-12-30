"""Check the same report in eight new processes. The first pair warms the filesystem."""
import os
from pathlib import Path
import subprocess
import sys
import time

before, after = sys.argv[1:]
variants = [("check", before), ("embedded", after)]
source = Path(__file__).with_name("report.yu")
environment = dict(os.environ, YUAMI_CACHE="off")
print("pair\torder\tvariant\tmicroseconds")
for pair in range(4):
    for order, (name, cli) in enumerate(variants):
        start = time.perf_counter_ns()
        result = subprocess.run(
            [cli, "check", source], capture_output=True, env=environment,
            timeout=60, check=True,
        )
        elapsed = time.perf_counter_ns() - start
        if result.stdout or result.stderr:
            raise RuntimeError(result)
        print(pair, order, name, elapsed // 1_000, sep="\t", flush=True)
    variants.reverse()

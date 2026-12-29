"""Compare both math_pdf builds with and without mimalloc THP on Linux."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import tempfile
from time import perf_counter_ns


def measure(work, task, target):
    source = Path(__file__).resolve().parents[3] / "examples" / f"yumark_{task}" / "main.yu"
    expected = (work / f"{task}-before.pdf").read_bytes()
    configs = (("before", "default"), ("after", "default"), ("before", "off"), ("after", "off"))
    # A balanced order with one warm-up block. Run each configuration
    # once at every position across the four blocks.
    orders = ((0, 1, 3, 2), (1, 2, 0, 3), (2, 3, 1, 0), (3, 0, 2, 1))
    for sample, order in enumerate(orders):
        for position, index in enumerate(order):
            build, thp = configs[index]
            env = dict(os.environ, YULANG_CACHE="off")
            env.pop("MIMALLOC_ALLOW_THP", None)
            if thp == "off":
                env["MIMALLOC_ALLOW_THP"] = "0"
            cmd = [work / f"target-{build}/release/examples/math_pdf",
                   "--timings", "--flow", source, target]
            target.unlink(missing_ok=True)
            previous = resource.getrusage(resource.RUSAGE_CHILDREN)
            start = perf_counter_ns()
            result = subprocess.run(cmd, text=True, stderr=subprocess.PIPE,
                                    stdout=subprocess.DEVNULL, timeout=30, check=True, env=env)
            elapsed = perf_counter_ns() - start
            current = resource.getrusage(resource.RUSAGE_CHILDREN)
            [report] = [line.removeprefix("timings_ns ") for line in result.stderr.splitlines()
                        if line.startswith("timings_ns ")]
            ns = dict(json.loads(report))
            ns.update(wall=elapsed, user=round((current.ru_utime - previous.ru_utime) * 1e9),
                      system=round((current.ru_stime - previous.ru_stime) * 1e9))
            output = target.read_bytes()
            if not output or output != expected:
                raise ValueError((task, build, thp, sample))
            print(json.dumps(dict(task=task, build=build, thp=thp, sample=sample, position=position,
                                  bytes=len(output), sha256=hashlib.sha256(output).hexdigest(),
                                  minor_faults=current.ru_minflt - previous.ru_minflt,
                                  major_faults=current.ru_majflt - previous.ru_majflt, ns=ns)),
                  flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("task", choices=["graphics", "paths"])
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        measure(args.work, args.task, Path(folder) / "output.pdf")

"""Compare two release builds of yu-core with the syntax feature on Linux."""
import argparse
import json
import os
import statistics
import subprocess
import sys
import tempfile
import time
from contextlib import ExitStack
from pathlib import Path

CASES = ("parity", "poly", "sum", "mix")
COUNT = 512
RUNS = 3


def compile_worker(lib, dest):
    # Cargo may place dependencies under deps or build/<crate>/<hash>/out.
    args = ["rustc", "--edition", "2024", "-O", Path(__file__).with_name("worker.rs")]
    for directory in [lib / "deps", *sorted(lib.glob("build/*/*/out"))]:
        if directory.is_dir():
            args.extend(["-L", f"dependency={directory}"])
    args.extend(["--extern", f"yu_core={lib / 'libyu_core.rlib'}", "-o", dest])
    subprocess.run(args, check=True)


def observe(worker, case):
    print(case, COUNT, file=worker.stdin, flush=True)
    return int(worker.stdout.readline())


def collect(binaries, cpu):
    os.sched_setaffinity(0, {cpu})
    records = []
    start = time.monotonic()
    with ExitStack() as stack:
        workers = {}
        for name, path in binaries.items():
            worker = stack.enter_context(subprocess.Popen(
                [path], text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE
            ))
            if worker.stdout.readline().strip() != "ready":
                raise RuntimeError(f"{name} failed to compile the scripts")
            workers[name] = worker
        for sample in range(RUNS + 1):
            for offset in range(len(CASES)):
                case = (sample + offset) % len(CASES)
                order = list(workers)
                if (sample + case) % 2:
                    order.reverse()
                for name in order:
                    ns = observe(workers[name], case)
                    records.append(dict(sample=sample, case=CASES[case], build=name,
                                        count=COUNT, ns=ns, cpu=cpu))
    for worker in workers.values():
        if worker.returncode:
            raise RuntimeError(f"worker exited with status {worker.returncode}")
    print(f"{time.monotonic() - start:.3f} s wall time", file=sys.stderr)
    return records


def summarize(records):
    for case in CASES:
        row = [case]
        medians = []
        for build in ("baseline", "candidate"):
            times = [r["ns"] / r["count"] / 1000 for r in records
                     if r["case"] == case and r["build"] == build and r["sample"]]
            mid = statistics.median(times)
            medians.append(mid)
            row.append(f"{mid:.3f} ({min(times):.3f}–{max(times):.3f})")
        row.append(f"{medians[0] / medians[1]:.2f}x")
        print(" | ".join(row), file=sys.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--cpu", type=int, default=8)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        binaries = {}
        for name in ("baseline", "candidate"):
            binaries[name] = Path(tmp) / name
            compile_worker(getattr(args, name), binaries[name])
        records = collect(binaries, args.cpu)
    for record in records:
        print(json.dumps(record))
    summarize(records)


if __name__ == "__main__":
    main()

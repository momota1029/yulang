"""Compare repeated batches in resident language workers on the same logical CPU."""
import argparse
import ctypes
from contextlib import ExitStack
import json
import os
from pathlib import Path
import shutil
from statistics import median
import subprocess
import sys
import tempfile
from time import clock_gettime_ns, perf_counter_ns

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from measure import build

# These binary fractions and their batch sums are exactly representable.
CASES = [
    ("dot", 8, sum(i * i for i in range(-100000, 100000)) / 16),
    ("product", 2, -1399108.0),
    ("gram", 3, 43.37890625),
    ("fib", 4, 46368),
    ("division", 8, -sum(n // 7 + n % 13 for n in range(1, 60001))),
]


def launch(args, tmp):
    commands = {}
    builds = [("before", args.before), ("after", args.after)]
    if args.jit:
        builds.extend(zip(("jit-before", "jit-after"), args.jit, strict=True))
    for name, path in builds:
        build(path, tmp / name, HERE / "run.rs")
        commands[name] = [tmp / name]
    if args.rust:
        subprocess.run(["rustc", "-O", "-C", "target-cpu=native", "--edition=2024",
                        HERE / "rust.rs", "-o", tmp / "rust"],
                       check=True)
        commands["Rust"] = [tmp / "rust"]
    shutil.copy(HERE / "run.ml", tmp)
    subprocess.run(["ocamlopt", "-O3", "-o", "native", "run.ml"], cwd=tmp, check=True)
    commands["OCaml"] = [tmp / "native"]
    commands["V8"] = ["node", HERE / "run.js"]
    if args.integers:
        return commands
    for name in ["NumPy", "SciPy"]:
        commands[name] = [sys.executable, "-B", HERE / "arrays.py", name.lower()]
    if "YU_R_EXEC" in os.environ:
        commands["R"] = [os.environ["YU_R_EXEC"], "--vanilla", "--slave", "-f", HERE / "arrays.R"]
    else:
        commands["R"] = ["Rscript", "--vanilla", HERE / "arrays.R"]
    return commands


def process_clock(pid):
    # Read the worker's own clock, including its other threads and excluding
    # any time the worker is descheduled while sharing a logical CPU.
    clock = ctypes.c_int()
    error = ctypes.CDLL(None).clock_getcpuclockid(pid, ctypes.byref(clock))
    if error:
        raise OSError(error, os.strerror(error))
    return clock.value


def run(commands, cpu, pairs, indices):
    os.sched_setaffinity(0, {cpu})
    records = []
    with ExitStack() as stack:
        workers = {}
        for name, cmd in commands.items():
            w = stack.enter_context(subprocess.Popen(
                cmd, text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE
            ))
            if w.stdout.readline().strip() != "ready":
                raise RuntimeError(f"{name} failed to start")
            workers[name] = w
        clocks = {name: process_clock(w.pid) for name, w in workers.items()}
        for sample in range(pairs + 1):
            for offset in range(len(indices)):
                index = indices[(sample + offset) % len(indices)]
                case, count, answer = CASES[index]
                order = list(workers)
                if index >= 3:
                    order = [name for name in order if name not in ("NumPy", "SciPy", "R")]
                if (sample + index) % 2:
                    order.reverse()
                for name in order:
                    w = workers[name]
                    clock = clocks[name]
                    used = clock_gettime_ns(clock)
                    start = perf_counter_ns()
                    print(index, count, file=w.stdin, flush=True)
                    line = w.stdout.readline()
                    ns = perf_counter_ns() - start
                    cpu_ns = clock_gettime_ns(clock) - used
                    if float(line) != answer * count:
                        raise ValueError((name, case, line, answer * count))
                    record = dict(sample=sample, case=case, name=name, count=count,
                                  ns=ns, cpu_ns=cpu_ns, cpu=cpu, result=answer)
                    print(json.dumps(record), flush=True)
                    records.append(record)
    if any(w.returncode for w in workers.values()):
        raise RuntimeError("worker failed to exit")
    return records


def summary(rows, key, pairs):
    print(key, file=sys.stderr)
    for case, _, _ in CASES:
        for name in dict.fromkeys(r["name"] for r in rows):
            times = [r[key]/r["count"]/1e6 for r in rows
                     if r["case"] == case and r["name"] == name and r["sample"]]
            if times:
                assert len(times) == pairs
                print(f"{case} {name} {median(times):.4f} ({min(times):.4f}–{max(times):.4f})",
                      file=sys.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("--jit", nargs=2, type=Path, metavar=("BEFORE", "AFTER"),
                        help="also compare two release builds with the jit feature")
    parser.add_argument("--rust", action="store_true", help="include a native Rust reference")
    parser.add_argument("--integers", action="store_true", help="measure only fib and division")
    parser.add_argument("--cpu", type=int, default=8)
    parser.add_argument("--pairs", type=int, choices=(3, 5), default=3)
    args = parser.parse_args()
    os.environ.update(OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1", OMP_NUM_THREADS="1",
                      YULANG_CACHE="off")
    with tempfile.TemporaryDirectory() as directory:
        commands = launch(args, Path(directory))
        start = perf_counter_ns()
        indices = range(3 if args.integers else 0, len(CASES))
        rows = run(commands, args.cpu, args.pairs, indices)
        print(f"{(perf_counter_ns()-start)/1e9:.3f} s total", file=sys.stderr)
        for key in ("cpu_ns", "ns"):
            summary(rows, key, args.pairs)


if __name__ == "__main__":
    main()

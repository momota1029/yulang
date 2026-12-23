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
COMPILE_CASES = ("independent", "constant-cycle", "forward-cycle")
RUNS = 3


def compile_worker(lib, dest, source, *, externs=(), cfgs=()):
    # Cargo may place dependencies under deps or build/<crate>/<hash>/out.
    args = ["rustc", "--edition", "2024", "-O", Path(__file__).with_name(source)]
    for cfg in cfgs:
        args.extend(["--cfg", cfg])
    dirs = [lib / "deps", *sorted(lib.glob("build/*/*/out"))]
    for directory in dirs:
        if directory.is_dir():
            args.extend(["-L", f"dependency={directory}"])
    for name in externs:
        paths = [p for d in dirs for p in d.glob(f"lib{name}-*.rlib")]
        if len(paths) != 1:
            raise ValueError(f"expected one {name} rlib under {lib}, found {len(paths)}")
        args.extend(["--extern", f"{name}={paths[0]}"])
    args.extend(["--extern", f"yu_core={lib / 'libyu_core.rlib'}", "-o", dest])
    subprocess.run(args, check=True)


def observe(worker, case, count):
    print(case, count, file=worker.stdin, flush=True)
    return int(worker.stdout.readline())


def collect(binaries, cpu, cases, count, args=(), *, peak_rss=False, measure=None, pairs=None):
    os.sched_setaffinity(0, {cpu})
    records = []
    start = time.monotonic()
    with ExitStack() as stack:
        workers = {}
        for name, path in binaries.items():
            options = args[name] if isinstance(args, dict) else args
            worker = stack.enter_context(subprocess.Popen(
                [path, *options], text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE
            ))
            if worker.stdout.readline().strip() != "ready":
                raise RuntimeError(f"{name} failed to initialize")
            workers[name] = worker
        repeats = RUNS if pairs is None else pairs
        for sample in range(repeats + 1):
            for offset in range(len(cases)):
                case = (sample + offset) % len(cases)
                order = list(workers)
                if (sample + case) % 2:
                    order.reverse()
                for name in order:
                    if measure is None:
                        fields = dict(ns=observe(workers[name], case, count))
                    else:
                        fields = measure(workers[name], case, count)
                    record = dict(sample=sample, case=cases[case], build=name,
                                  count=count, **fields, cpu=cpu)
                    if peak_rss:
                        # High water mark since process startup, including compilation.
                        status = Path(f"/proc/{workers[name].pid}/status").read_text()
                        peak = next(s for s in status.splitlines() if s.startswith("VmHWM:"))
                        record["peak_kib"] = int(peak.split()[1])
                    records.append(record)
    for worker in workers.values():
        if worker.returncode:
            raise RuntimeError(f"worker exited with status {worker.returncode}")
    print(f"{time.monotonic() - start:.3f} s wall time", file=sys.stderr)
    return records


def summarize(records, cases):
    for case in cases:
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


def fit_files(directory):
    # Signed unit vectors. Odds are 2 or 1/2, alternating by column.
    block = []
    for j in range(16):
        for sign in (-1, 1):
            row = [0] * 16
            row[j] = sign
            yes = 2 if (sign > 0) == (j % 2 == 0) else 1
            for i in range(3):
                fields = [*row, 2.5 + sign * (j + 1), int(i < yes)]
                block.append(",".join(map(str, fields)) + "\n")
    train, test = directory / "train.csv", directory / "test.csv"
    train.write_text("".join(block * 16))
    test.write_text("".join(reversed(block)))
    return [train, test]


def training_files(directory):
    """Example 22, six fractional digits, CRLF, 12,288 rows and 96 holdouts."""
    def decimal_fields(row):
        *xs, label = row.split(",")
        return ",".join([*(format(float(x), ".6f") for x in xs), label])

    train, test = fit_files(directory)
    for f in (train, test):
        lines = f.read_text().splitlines()
        f.write_bytes("".join(decimal_fields(row) + "\r\n" for row in lines).encode())
    large = directory / "large.csv"
    large.write_bytes(train.read_bytes() * 8)
    assert large.stat().st_size == 1933440 and test.stat().st_size == 15105
    return large, test


def check_fit(binaries):
    import ast
    import math

    baseline, candidate = (p.with_suffix(".out").read_bytes() for p in binaries.values())
    if baseline != candidate:
        raise ValueError("different fit outputs")
    linear, logistic, passes, rows, rmse, loss, counts = candidate.decode().splitlines()
    if (passes, rows, counts) != ("logistic passes 5", "test rows 96", "TN FP FN TP (32, 16, 16, 32)"):
        raise ValueError("unexpected pass count or classification")
    actual = [*ast.literal_eval(linear.removeprefix("linear ")),
              *ast.literal_eval(logistic.removeprefix("logistic ")),
              float(rmse.removeprefix("RMSE ")), float(loss.removeprefix("mean log loss "))]
    expected = [2.5, *range(1, 17), 0, *([math.log(2), -math.log(2)] * 8),
                0, math.log(3) - 2 * math.log(2) / 3]
    if len(actual) != len(expected) or not all(abs(x-y) < 1e-9 for x, y in zip(actual, expected)):
        raise ValueError("unexpected coefficients or loss")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--cpu", type=int, default=8)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--fit", action="store_true", help="time two streaming fits with 16 predictors")
    modes.add_argument("--dense", action="store_true", help="time a binary64 matrix regression residual")
    modes.add_argument("--compile", action="store_true", help="time Program::compile")
    args = parser.parse_args()
    if args.dense:
        source, cases, count = "worker.rs", ("dense",), 4
    elif args.fit:
        source, cases, count = "fit.rs", ("fit",), 1
    elif args.compile:
        source, cases, count = "compile.rs", COMPILE_CASES, 32
    else:
        source, cases, count = "worker.rs", CASES, 512
    with tempfile.TemporaryDirectory() as tmp:
        binaries = {}
        for name in ("baseline", "candidate"):
            binaries[name] = Path(tmp) / name
            compile_worker(getattr(args, name), binaries[name], source)
        options = fit_files(Path(tmp)) if args.fit else ["--dense"] if args.dense else []
        records = collect(binaries, args.cpu, cases, count, options)
        if args.fit:
            check_fit(binaries)
    for record in records:
        print(json.dumps(record))
    summarize(records, cases)


if __name__ == "__main__":
    main()

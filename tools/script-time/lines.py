"""Compare peak RSS and end-to-end time of two Yulang CLIs on Linux."""
import argparse
import os
import statistics
import tempfile
import time
from contextlib import chdir
from pathlib import Path


def measure(binary, source, stages, filtered):
    # Keep the script output out of the measurement report. wait4 returns
    # this child's high-water mark, including the CLI and the input text.
    redirect = (os.POSIX_SPAWN_OPEN, 1, "output", os.O_CREAT | os.O_TRUNC | os.O_WRONLY, 0o600)
    start = time.monotonic()
    argv = [binary, "run", source]
    if stages and not filtered:
        argv.extend(["--", "line-input.csv"])
    pid = os.posix_spawn(binary, argv, os.environ, file_actions=[redirect])
    _, status, usage = os.wait4(pid, 0)
    elapsed = time.monotonic() - start
    output = Path("output").read_bytes()
    if status:
        raise RuntimeError(f"{binary} failed with status {status}")
    if stages:
        output = output.decode().splitlines()
        if filtered:
            expected = ["(500000, 374999750000, 874999750000)"] * 2
        else:
            expected = [f"({g}, 500, {3500000 + 500 * g})" for g in range(1000)]
            expected.append("(500000, 3749750000)")
        if output[:-stages] != expected:
            raise RuntimeError(f"incorrect totals or input counts from {binary}")
        times = tuple(int(n) / 1e9 for n in output[-stages:])
        if any(t <= 0 for t in times):
            raise RuntimeError("non-monotone system clock")
        return elapsed, usage.ru_maxrss, *times
    if output != b"(1000001, 8779000)\n":
        raise RuntimeError(f"unexpected result from {binary}")
    return elapsed, usage.ru_maxrss


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--cpu", type=int, default=8)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--filtered", action="store_true",
                      help="build two integer columns, filter rows and reduce both with fold and for")
    mode.add_argument("--groups", action="store_true",
                      help="compare chunk reads, line folds and all 1000 groups on both builds")
    mode.add_argument("--columns", action="store_true",
                      help="also time integer column construction and sums after the group workload")
    mode.add_argument("--file-fold", action="store_true",
                      help="use file::fold_lines in the candidate (same binary allowed)")
    args = parser.parse_args()
    binaries = [str(path.resolve(strict=True)) for path in (args.baseline, args.candidate)]
    source = Path(__file__).resolve().with_name("lines.yu")
    candidate = source.with_name("file-fold.yu") if args.file_fold else source
    sources = [str(source), str(candidate)]
    os.sched_setaffinity(0, {args.cpu})
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        if not args.filtered:
            # 100 periods of the integer table from the data plan.
            period = "".join(f"{i % 1000},{i}\n" for i in range(10000)).encode()
            with open("line-input.csv", "wb") as data:
                for _ in range(100):
                    data.write(period)
        units = ["s", "KiB"]
        if args.filtered:
            units += ["build_s", "filtered_fold_s", "filtered_for_s"]
            sources = [str(source.with_name("filtered.yu"))] * 2
        elif args.groups or args.columns:
            units += ["read_s", "fold_s", "group_s"]
            prelude = source.with_name("group-timing.yu").read_text()
            example = source.parents[2] / "examples" / "16_grouped_file.yu"
            script = prelude + "\n" + example.read_text() + """
my finished = std::time::clock::now()
say (std::time::instant_since read before).nanos
say (std::time::instant_since folded read).nanos
say (std::time::instant_since finished folded).nanos
"""
            if args.columns:
                units += ["build_s", "sum_fold_s", "sum_for_s"]
                script += source.with_name("column-timing.yu").read_text()
            Path("combined.yu").write_text(script)
            sources = ["combined.yu", "combined.yu"]
        results = [[], []]
        start = time.monotonic()
        for sample in range(4):
            for build in (sample % 2, 1 - sample % 2):
                values = measure(binaries[build], sources[build], len(units) - 2, args.filtered)
                report = " ".join(f"{v:.6f} {u}" for v, u in zip(values, units))
                print(f"{sample=} {build=} {report}", flush=True)
                if sample:
                    results[build].append(values)
        print(f"{time.monotonic() - start:.3f} s wall time")
        for name, samples in zip(("baseline", "candidate"), results):
            for unit, values in zip(units, zip(*samples)):
                print(name, unit, statistics.median(values), min(values), max(values))


if __name__ == "__main__":
    main()

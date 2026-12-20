"""Compare peak RSS and end-to-end time of two Yulang CLIs on Linux."""
import argparse
import os
import statistics
import tempfile
import time
from contextlib import chdir
from pathlib import Path


def measure(binary, source):
    # Keep the script output out of the measurement report. wait4 returns
    # this child's high-water mark, including the CLI and the input text.
    redirect = (os.POSIX_SPAWN_OPEN, 1, "output", os.O_CREAT | os.O_TRUNC | os.O_WRONLY, 0o600)
    start = time.monotonic()
    pid = os.posix_spawn(binary, [binary, "run", source], os.environ, file_actions=[redirect])
    _, status, usage = os.wait4(pid, 0)
    elapsed = time.monotonic() - start
    if status or Path("output").read_bytes() != b"(1000001, 8779000)\n":
        raise RuntimeError(f"unexpected result from {binary}")
    return elapsed, usage.ru_maxrss


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--cpu", type=int, default=8)
    parser.add_argument("--file-fold", action="store_true",
                        help="use file::fold_lines in the candidate (same binary allowed)")
    args = parser.parse_args()
    binaries = [str(path.resolve(strict=True)) for path in (args.baseline, args.candidate)]
    source = Path(__file__).resolve().with_name("lines.yu")
    candidate = source.with_name("file-fold.yu") if args.file_fold else source
    sources = [str(source), str(candidate)]
    os.sched_setaffinity(0, {args.cpu})
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        # 100 periods of the integer table from the data plan.
        period = "".join(f"{i % 1000},{i}\n" for i in range(10000)).encode()
        with open("line-input.csv", "wb") as data:
            for _ in range(100):
                data.write(period)
        results = [[], []]
        start = time.monotonic()
        for sample in range(4):
            for build in (sample % 2, 1 - sample % 2):
                elapsed, rss = measure(binaries[build], sources[build])
                print(f"{sample=} {build=} {elapsed:.6f} s {rss} KiB", flush=True)
                if sample:
                    results[build].append((elapsed, rss))
        print(f"{time.monotonic() - start:.3f} s wall time")
        for name, samples in zip(("baseline", "candidate"), results):
            for unit, values in zip(("s", "KiB"), zip(*samples)):
                print(name, unit, statistics.median(values), min(values), max(values))


if __name__ == "__main__":
    main()

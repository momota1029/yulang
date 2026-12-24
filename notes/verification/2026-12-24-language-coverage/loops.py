"""Start each CLI on the same three inputs. Check every answer, including warmups."""

import argparse
import csv
import os
from pathlib import Path
import statistics
import subprocess
import sys
import time


ROOT = Path(__file__).resolve().parent
CASES = {"collatz": 10_753_840, "sieve": 78_498, "fib": 832_040}


def run(command, case, env):
    start = time.perf_counter_ns()
    p = subprocess.run(command, cwd=ROOT, env=env, capture_output=True, timeout=120)
    elapsed = time.perf_counter_ns() - start
    expected = f"{CASES[case]}\n".encode()
    if p.returncode or p.stdout != expected or p.stderr:
        raise RuntimeError((command, p.returncode, p.stdout[:400], p.stderr[:400]))
    return elapsed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", nargs="+", metavar="NAME=PATH")
    parser.add_argument("--rounds", type=int, default=3)
    parser.add_argument("--cases", nargs="+", choices=CASES, default=list(CASES))
    options = parser.parse_args()
    if options.rounds < 1:
        parser.error("need at least one round")
    executables = {}
    for value in options.binary:
        name, sep, path = value.partition("=")
        if not name or not sep or name in executables or name == "python":
            parser.error("use distinct labels in NAME=PATH")
        executables[name] = str(Path(path).resolve(strict=True))
    env = dict(os.environ, YULANG_CACHE="off", PYTHONDONTWRITEBYTECODE="1")
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["case", "round", "engine", "ns", "answer"])
    for case in options.cases:
        commands = {k: [v, "run", f"{case}.yu"] for k, v in executables.items()}
        commands["python"] = [sys.executable, f"{case}.py"]
        samples = {key: [] for key in commands}
        names = list(commands)
        for i in range(options.rounds + 1):
            order = names[i % len(names):] + names[:i % len(names)]
            for name in order:
                ns = run(commands[name], case, env)
                if i:
                    samples[name].append(ns / 1e6)
                writer.writerow([case, i, name, ns, CASES[case]])
                sys.stdout.flush()
        for key, times in samples.items():
            median = statistics.median(times)
            print(f"{case} {key} {median:.3f} ms [{min(times):.3f}, {max(times):.3f}]",
                  file=sys.stderr)


if __name__ == "__main__":
    main()

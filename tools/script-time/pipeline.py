"""Separate native preparation, compilation, execution and final checks on Linux."""
import argparse
import json
import os
import statistics
import sys
import tempfile
from pathlib import Path

import compare

PHASES = ("setup_ns", "compile_ns", "run_ns", "finish_ns", "ns")


def observe(worker, case, count):
    if count != 1:
        raise ValueError("each observation must prepare and run one file")
    print(case, file=worker.stdin, flush=True)
    row = worker.stdout.readline().split()
    if len(row) != 7 or row[0] != str(case) or row[1] not in {"registers", "script"}:
        raise RuntimeError(f"invalid pipeline response: {row}")
    times = dict(zip(PHASES, map(int, row[2:]), strict=True))
    if sum(times[k] for k in PHASES[:-1]) != times["ns"]:
        raise RuntimeError("phase times do not add up")
    return dict(engine=row[1], **times)


def summarize(records):
    for build in ("baseline", "candidate"):
        group = [r for r in records if r["build"] == build and r["sample"]]
        print(build, sorted({r["engine"] for r in group}), file=sys.stderr)
        for key in PHASES:
            ms = [r[key] / 1e6 for r in group]
            label = "total" if key == "ns" else key.removesuffix("_ns")
            print(f"{label} {statistics.median(ms):.3f} ({min(ms):.3f}–{max(ms):.3f}) ms",
                  file=sys.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("source", type=Path)
    parser.add_argument("expected", type=Path, help="exact standard output, including newlines")
    parser.add_argument("--cpu", type=int, required=True)
    parser.add_argument("--pairs", type=int, default=compare.RUNS, help="measured pairs after warm-up")
    parser.add_argument("--register-runs", type=int, help="compile once and time N fresh calls per sample")
    args = parser.parse_args()
    if args.pairs < 1 or (args.register_runs is not None and args.register_runs < 1):
        parser.error("pair and run counts must be positive")
    os.environ["YULANG_CACHE"] = "off"
    worker = "invocations.rs" if args.register_runs else "pipeline.rs"
    cases = [args.source.name]
    with tempfile.TemporaryDirectory() as directory:
        workers = {}
        for key in ("baseline", "candidate"):
            workers[key] = Path(directory) / key
            compare.compile_worker(getattr(args, key), workers[key], worker, externs=["mimalloc"])
        records = compare.collect(workers, args.cpu, cases, args.register_runs or 1,
                                  [args.source, args.expected], pairs=args.pairs,
                                  measure=None if args.register_runs else observe)
    for record in records:
        print(json.dumps(record))
    if args.register_runs:
        compare.summarize(records, cases)
    else:
        summarize(records)


if __name__ == "__main__":
    main()

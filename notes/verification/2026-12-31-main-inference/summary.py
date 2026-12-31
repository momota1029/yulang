"""Summarize a complete probe.rs --pair run. Times in ms per input group."""

import argparse
import json
import statistics


def describe(values):
    return f"{statistics.median(values):.3f} ({min(values):.3f}–{max(values):.3f})"


def report(path, metric):
    groups = {}
    counts = {}
    cpus = set()
    with open(path) as f:
        for line in f:
            row = json.loads(line)
            cpus.add(row["cpu"])
            if counts.setdefault(row["case"], row["count"]) != row["count"]:
                raise ValueError("unequal batch sizes")
            case = groups.setdefault(row["case"], {})
            sample = case.setdefault(row["sample"], {})
            if row["build"] in sample:
                raise ValueError("duplicate measurement")
            sample[row["build"]] = row[metric] / row["count"] / 1e6
    if len(cpus) != 1 or len(groups) != 20:
        raise ValueError("expected 20 groups and a single CPU")
    print("| case | baseline | candidate | paired Δ (%) |")
    print("|---|---:|---:|---:|")
    for name, case in groups.items():
        if set(case) != {0, 1, 2, 3} or any(
            set(pair) != {"baseline", "candidate"} for pair in case.values()
        ):
            raise ValueError(f"missing paired measurement for {name}")
        del case[0]  # Warm-up
        before = [s["baseline"] for s in case.values()]
        after = [s["candidate"] for s in case.values()]
        delta = [100 * (b / a - 1) for a, b in zip(before, after)]
        print(
            f"| {name} | {describe(before)} | {describe(after)} | {describe(delta)} |"
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path")
    parser.add_argument("--wall", action="store_true")
    args = parser.parse_args()
    report(args.path, "wall_ns" if args.wall else "cpu_ns")

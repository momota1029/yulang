"""Check both runs and reduce the 20 inputs to the previous seven workloads."""
import csv
import json
from pathlib import Path
from statistics import median
import sys

from instrument import GROUPS, PHASES

CASES = {
    "article": [0], "regular": range(1, 15), "two_args": [15],
    "record": [16], "fit21": [17], "fit22": [18], "flat": [19],
}


def read(path, timed):
    lines = iter(path.read_text().splitlines())
    if not next(lines).startswith("prelude "):
        raise ValueError(path)
    rows = []
    for _ in range(20):
        if timed:
            line = next(lines)
            if not line.startswith("@"):
                raise ValueError(line)
            report = json.loads(line[1:])
        name, size, build, run, words, total = next(lines).rsplit(maxsplit=5)
        row = dict(name=name, size=int(size), words=int(words), build=int(build),
                   run=int(run), total=int(total))
        if timed:
            ns, calls = report["ns"], report["calls"]
            if sum(ns) != row["build"]:
                raise ValueError(f"non-exclusive timings in {path}: {name}")
            row.update(zip(PHASES, ns, strict=True))
            row.update(zip((p + "_calls" for p in PHASES), calls, strict=True))
            for key in ("Shape", "Emit", "Closed", "Link"):
                if row[key + "_calls"] != 1:
                    raise ValueError(f"expected one {key} before execution: {name}")
        rows.append(row)
    if list(lines):
        raise ValueError(f"unexpected extra inputs in {path}")
    return rows


def collect(out):
    reference = None
    for trial in range(4):
        base = read(out / f"b{trial}.txt", False)
        timed = read(out / f"t{trial}.txt", True)
        for run in (base, timed):
            inputs = [(r["name"], r["size"], r["words"]) for r in run]
            if reference is None:
                reference = inputs
            if inputs != reference:
                raise ValueError(f"inputs or control steps differ in pair {trial}")
        if trial == 0:
            continue
        for label, indexes in CASES.items():
            row = dict(case=label, trial=trial)
            for key in ["size", "words", "build", "run", "total", *PHASES]:
                row[key] = sum(timed[i][key] for i in indexes)
            for key in ("build", "run", "total"):
                row["base_" + key] = sum(base[i][key] for i in indexes)
            for phase in PHASES:
                key = phase + "_calls"
                row[key] = sum(timed[i][key] for i in indexes)
            yield row


def summarize(data):
    for case in CASES:
        rows = [r for r in data if r["case"] == case]
        if sorted(r["trial"] for r in rows) != [1, 2, 3]:
            raise ValueError(case)
        print(f"{case}  {rows[0]['size']} bytes  {rows[0]['words']} control steps")
        print("  phase             ms (median, min, max)           share   calls")
        for r in rows:
            for group, phases in GROUPS.items():
                r[group] = sum(r[p] for p in phases.split())
            if sum(r[group] for group in GROUPS) != r["build"]:
                raise ValueError(f"phase sum mismatch: {case}")
        phases = list(dict.fromkeys(["base_build", "build", *GROUPS, *PHASES]))
        for phase in phases:
            ms = [r[phase] / 1e6 for r in rows]
            # The plain binary has no exclusive phase breakdown.
            share = "-" if phase == "base_build" else f"{median(r[phase] / r['build'] for r in rows):.1%}"
            count = median(r[phase + "_calls"] for r in rows) if phase in PHASES and phase != "Front" else "-"
            print(f"  {phase:14} {median(ms):8.3f} [{min(ms):8.3f}, {max(ms):8.3f}]"
                  f" {share:>6} {count:>7}")


if __name__ == "__main__":
    path = Path(sys.argv[1])
    if path.is_dir():
        data = list(collect(path))
        with (path / "samples.tsv").open("w", newline="") as f:
            writer = csv.DictWriter(f, fieldnames=data[0], delimiter="\t", lineterminator="\n")
            writer.writeheader()
            writer.writerows(data)
    else:
        with path.open() as f:
            data = [{k: v if k == "case" else int(v) for k, v in row.items()}
                    for row in csv.DictReader(f, delimiter="\t")]
    summarize(data)

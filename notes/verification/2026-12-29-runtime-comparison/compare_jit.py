"""Run two versions of one engine together with the six other implementations."""
import argparse
import csv
import os
from pathlib import Path
from runpy import run_path
from statistics import median

report = run_path(str(Path(__file__).with_name("report.py")))
common = report["helpers"]
names = common["ANSWERS"]
participants = ("before-jit", "after-jit", *common["OTHER"])


def compare(folder, inputs, versions):
    if len(os.sched_getaffinity(0)) != 1:
        raise ValueError("select one CPU")
    folder = folder.resolve()
    paths = {k: v.resolve(strict=True) for k, v in zip(participants, versions)}
    common["driver"]["prepare"](folder, folder / "timed", inputs)
    for p, name, runtime in common["schedule"](inputs, participants, 3):
        cpu, times = common["run"](folder, paths, name, runtime)
        yield p, name, runtime, names[name], cpu, *times


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("inputs", choices=names, nargs="+")
    parser.add_argument("--run", type=Path, nargs=3, metavar=("FOLDER", "BEFORE", "AFTER"))
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    if len(args.inputs) != len(set(args.inputs)):
        parser.error("duplicate input")
    path = args.output / "total.csv"
    if args.run:
        with path.open("x") as file:
            writer = csv.writer(file, lineterminator="\n")
            n = common["WARM"] + common["KEEP"]
            writer.writerow(["pass", "input", "binary", "answer", "process_cpu_ns",
                             *(f"ns_{i}" for i in range(n))])
            for row in compare(args.run[0], args.inputs, args.run[1:]):
                writer.writerow(row)
                file.flush()
    table = report["load"](path, args.inputs, participants)
    report["summary"](table, args.output / "summary.csv")
    print("| 入力 | 変更前 | 変更後 | " + " | ".join(common["OTHER"]) + " |")
    print("| --- | " + " ---: |" * len(participants))
    for name in args.inputs:
        cells = [f"{median(table[name, r])/1e6:.3f}" if (name, r) in table else "—"
                 for r in participants]
        print(f"| `{name}` | " + " | ".join(cells) + " |")


if __name__ == "__main__":
    main()

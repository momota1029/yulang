"""Validate the schedule and summarize all retained rounds by implementation."""
from collections import defaultdict
import csv
from pathlib import Path
from runpy import run_path
from statistics import median, quantiles
import sys

helpers = run_path(str(Path(__file__).with_name("run.py")))
answers = helpers["ANSWERS"]
models = [*helpers["YUAMI"], *helpers["OTHER"]]
warm, keep = helpers["WARM"], helpers["KEEP"]


def load(path, inputs=answers, runtimes=models):
    with path.open() as file:
        rows = list(csv.DictReader(file))
    schedule = [(int(r["pass"]), r["input"], r["binary"]) for r in rows]
    if schedule != list(helpers["schedule"](inputs, runtimes, 3)):
        raise ValueError("incomplete measurement or incorrect process order")
    table = defaultdict(list)
    for row in rows:
        key = row["input"], row["binary"]
        all_times = [int(row[f"ns_{i}"]) for i in range(warm + keep)]
        if (int(row["answer"]) != answers[key[0]] or min(all_times) < 0
                or int(row["process_cpu_ns"]) <= 0):
            raise ValueError(key)
        table[key].extend(all_times[warm:])
    return table


def summary(table, output):
    with output.open("w") as file:
        writer = csv.writer(file, lineterminator="\n")
        writer.writerow(["input", "binary", "n", "min_ns", "q1_ns", "median_ns", "q3_ns",
                         "max_ns", "pass0_ns", "pass1_ns", "pass2_ns"])
        for name in answers:
            for runtime in models:
                if (name, runtime) not in table:
                    continue
                values = table[name, runtime]
                if len(values) != 3 * keep:
                    raise ValueError((name, runtime))
                qs = quantiles(values, method="inclusive")
                writer.writerow([name, runtime, len(values), min(values), *qs, max(values),
                                 *(median(values[i:i+keep]) for i in range(0, len(values), keep))])


def print_table(table):
    def cell(name, model):
        if (name, model) not in table:
            return "—"
        return f"{median(table[name, model])/1e6:.3f}"

    def change(name, before, after):
        ratio = median(table[name, after]) / median(table[name, before])
        return f"{(ratio-1)*100:+.2f}%".replace("-", "−")

    print("| 入力 | 通常版の前後 (ms) | 変化 | JIT 版の前後 (ms) | 変化 |")
    print("| --- | ---: | ---: | ---: | ---: |")
    for name in answers:
        line = [f"`{name}`"]
        for a, b in [("before", "after"), ("before-jit", "after-jit")]:
            line.extend([f"{cell(name, a)} → {cell(name, b)}", change(name, a, b)])
        print("| " + " | ".join(line) + " |")
    print()
    cols = ["after", "after-jit", *helpers["OTHER"]]
    print("| 入力 | 通常版 | JIT 版 | " + " | ".join(helpers["OTHER"]) + " |")
    print("| --- | " + " ---: |" * len(cols))
    for name in answers:
        print(f"| `{name}` | " + " | ".join(cell(name, m) for m in cols) + " |")


if __name__ == "__main__":
    data = load(Path(sys.argv[1]))
    summary(data, Path(sys.argv[2]))
    print_table(data)

"""Pin independent histories to one CPU and take turns for each file."""
from pathlib import Path
from statistics import median
import csv
import os
import subprocess
import sys

modes = ("plain", "notify", "memo", "both")
parts = {"all": range(43), "large": range(3), "rest": range(3, 43)}


def order(run, file):
    return [modes[(x + run + file) % 4] for x in (0, 1, 3, 2)]


def read(path):
    with path.open() as f:
        return list(csv.DictReader(f))


def write(path, rows):
    with path.open("w") as f:
        w = csv.DictWriter(f, rows[0].keys(), lineterminator="\n")
        w.writeheader()
        w.writerows(rows)


def measure(folder, cpu):
    workers = {}
    try:
        for mode in modes:
            w = subprocess.Popen(["taskset", "-c", cpu, folder / "single/test"],
                                 env=dict(os.environ, YU_SIGNAL=mode),
                                 stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
            workers[mode] = w
            assert w.stdout.readline().strip() == "ready"
        with (folder / "time.csv").open("w") as f:
            out = csv.writer(f, lineterminator="\n")
            out.writerow(("run", "file", "turn", "mode", "thread_ns", "elapsed_ns"))
            for run in range(4):
                for file in range(43):
                    for turn, mode in enumerate(order(run, file)):
                        w = workers[mode]
                        print(file, 1, file=w.stdin, flush=True)
                        thread, wall = map(int, w.stdout.readline().split())
                        out.writerow((run, file, turn, mode, thread, wall))
                f.flush()
                print("finished", run, flush=True)
        for w in workers.values():
            w.stdin.close()
            assert w.wait(timeout=10) == 0
    finally:
        for w in workers.values():
            if w.poll() is None:
                w.kill()
            w.wait()


def summarize(p):
    allocation = []
    names = None
    for mode in modes:
        rows = read(p / f"{mode}-alloc.csv")
        cases = [r["case"] for r in rows]
        assert len(rows) == 86 and cases[:43] == cases[43:]
        assert names is None or names == cases
        assert cases[:3] == ["stationarity", "regression", "pcatools"]
        names = cases
        for run in (0, 1):
            batch = rows[43*run:43*run+43]
            for part, ids in parts.items():
                allocation.append(dict(mode=mode, run=run, part=part,
                    count=sum(int(batch[i]["events"]) for i in ids),
                    bytes=sum(int(batch[i]["units"]) for i in ids),
                    live_after=int(batch[ids[-1]]["live_delta"])))
    write(p / "allocation.csv", allocation)
    rows = read(p / "time.csv")
    data = {(int(r["run"]), int(r["file"]), r["mode"]): r for r in rows}
    assert len(data) == len(rows) == 4 * 4 * 43
    for (r, f, m), row in data.items():
        assert order(r, f)[int(row["turn"])] == m
    summary = []
    for part, ids in parts.items():
        for metric in ("thread_ns", "elapsed_ns"):
            for mode in modes:
                ts = [sum(int(data[j, i, mode][metric]) for i in ids)/1e6 for j in range(4)]
                if mode == "plain":
                    plain = ts
                row = dict(part=part, metric=metric.replace("_ns", "_ms"), mode=mode)
                change = [100 * (b / a - 1) for a, b in zip(plain, ts, strict=True)]
                for key, values in (("ms", ts), ("change_pct", change)):
                    row[key + "_first"] = round(values[0], 4)
                    for name, fun in (("median", median), ("min", min), ("max", max)):
                        row[key + "_" + name] = round(fun(values[1:]), 4)
                summary.append(row)
    write(p / "summary.csv", summary)


if __name__ == "__main__":
    p = Path(sys.argv[1])
    if len(sys.argv) > 2:
        measure(p, sys.argv[2])
    summarize(p)

"""Run independent histories in a rotating order on one CPU."""
from pathlib import Path
from statistics import median
import csv
import os
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "2027-01-02-inference-signal"))
from stats import read, write

modes = ("strict", "exact", "split")
parts = dict(all=range(43), large=range(3), rest=range(3,43),
             stationarity=[0], regression=[1], pcatools=[2])


def order(run, file, modes):
    shift = (run + file) % len(modes)
    if len(modes) == 2:
        return modes[shift:] + modes[:shift]
    seq = modes if file % 2 == 0 else modes[::-1]
    return seq[shift:] + seq[:shift]


def noisy(rows):
    def cost(m, j):
        return sum(int(r["elapsed_ns"]) for r in rows
                   if r["mode"] == m and int(r["run"]) == j)
    delta = [100 * (cost("split", j) / cost("strict", j) - 1) for j in (1, 2, 3)]
    return abs(median(delta)) <= 10 or max(delta) - min(delta) > 10


def wait_idle(cpu):
    # Bound the wait for an idle interval before the diagnostic pair.
    def ticks():
        with open("/proc/stat") as f:
            line = next(l for l in f if l.startswith(f"cpu{cpu} "))
        return list(map(int, line.split()[1:9]))
    a = ticks()
    for _ in range(40):
        time.sleep(2)
        b = ticks()
        if b[3] - a[3] > 0.83 * (sum(b) - sum(a)):
            break
        a = b


def measure(p, cpu, modes, log):
    workers = {}
    try:
        for mode in modes:
            proc = subprocess.Popen(["taskset", "-c", cpu, p / "single/test"],
                env=dict(os.environ, YU_BOUNDARY=mode),
                stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
            workers[mode] = proc
            assert proc.stdout.readline().strip() == "ready"
        with (p / log).open("w") as f:
            out = csv.writer(f, lineterminator="\n")
            out.writerow(("run", "file", "turn", "mode", "thread_ns", "elapsed_ns"))
            for run in range(6):
                for file in range(43):
                    for turn, mode in enumerate(order(run, file, modes)):
                        proc = workers[mode]
                        print(file, 1, file=proc.stdin, flush=True)
                        thread, wall = map(int, proc.stdout.readline().split())
                        out.writerow((run, file, turn, mode, thread, wall))
                f.flush()
                print("finished", run, flush=True)
                if run == 3 and len(modes) == 3 and not noisy(read(p / log)):
                    break
        for proc in workers.values():
            proc.stdin.close()
            assert proc.wait(timeout=10) == 0
    finally:
        for proc in workers.values():
            if proc.poll() is None:
                proc.kill()
            proc.wait()


def allocation(p):
    allocations = []
    names = None
    for mode in modes:
        data = read(p / f"{mode}-alloc.csv")
        files = [r["case"] for r in data]
        assert files[:3] == ["stationarity", "regression", "pcatools"]
        assert len(files) == 86 and files[:43] == files[43:]
        assert names is None or files == names
        names = files
        for j in range(2):
            batch = data[j*43:j*43+43]
            for part, ids in parts.items():
                allocations.append(dict(mode=mode, run=j, part=part,
                    count=sum(int(batch[i]["events"]) for i in ids),
                    bytes=sum(int(batch[i]["units"]) for i in ids),
                    live_after=int(batch[ids[-1]]["live_delta"])))
    write(p / "allocation.csv", allocations)


def summarize(p, modes, log, out):
    rows = read(p / log)
    n = 6 if len(modes) == 2 or noisy(rows) else 4
    assert len(rows) == 43 * len(modes) * n
    for k, r in enumerate(rows):
        j, t = divmod(k, 43 * len(modes))
        i, slot = divmod(t, len(modes))
        assert (int(r["run"]), int(r["file"]), int(r["turn"]), r["mode"]) == (j,i,slot,order(j,i,modes)[slot])
    summary = []
    for part, ids in parts.items():
        for metric in ("thread_ns", "elapsed_ns"):
            values = {(m, j): sum(int(r[metric]) for r in rows if r["mode"] == m
                                  and int(r["run"]) == j and int(r["file"]) in ids)/1e6
                      for m in modes for j in range(n)}
            for m in modes:
                stats = dict(part=part, metric=metric[:-3], mode=m, samples=n-1)
                ms = [values[m, j] for j in range(n)]
                change = [100 * (ms[j] / values["strict", j] - 1) for j in range(n)]
                for label, series in (("ms", ms), ("change_pct", change)):
                    stats[label+"_first"] = round(series[0],4)
                    for name, fun in (("median", median), ("min", min), ("max", max)):
                        stats[label+"_"+name] = round(fun(series[1:]),4)
                summary.append(stats)
    write(p / out, summary)


if __name__ == "__main__":
    p = Path(sys.argv[1])
    if len(sys.argv) > 2:
        measure(p, sys.argv[2], modes, "time.csv")
        wait_idle(sys.argv[3])
        measure(p, sys.argv[3], ("strict","split"), "pair.csv")
    allocation(p)
    summarize(p, modes, "time.csv", "summary.csv")
    summarize(p, ("strict","split"), "pair.csv", "paired.csv")

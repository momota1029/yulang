"""Interleave three independent processes, preserving each process's own history."""
import csv
import os
from pathlib import Path
from statistics import median
import subprocess
import sys

modes = ("base", "guard", "delta")


def flatten():
    s = sys.stdin.read()
    anchor = "    let inputs = cases();"
    assert s.count(anchor) == 1
    print(s.replace(anchor, """
    let inputs: Vec<_> = cases().into_iter().flat_map(|c|c.files)
        .map(|f| Input { name: f.0.display().to_string(), batch: 1, files: vec![f] })
        .collect();
    assert_eq!(inputs.len(), 43);"""), end="")


def measure(folder, cpu):
    children = {}
    try:
        for mode in modes:
            p = subprocess.Popen(["taskset","-c",cpu,folder/"single/test"],
                env=dict(os.environ, YU_CUT=mode),
                stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
            children[mode] = p
            assert p.stdout.readline().strip() == "ready"
        with (folder/"time.csv").open("w") as f:
            out = csv.writer(f,lineterminator="\n")
            out.writerow(("run","file","turn","mode","thread_ns","elapsed_ns"))
            for run in range(4):
                for file in range(43):
                    # Reverse on alternate files and rotate on every pass.
                    order = modes if file % 2 == 0 else modes[::-1]
                    j = (file + run) % 3
                    for turn, mode in enumerate(order[j:]+order[:j]):
                        p = children[mode]
                        print(file,1,file=p.stdin,flush=True)
                        cpu_ns,wall_ns = map(int,p.stdout.readline().split())
                        out.writerow((run,file,turn,mode,cpu_ns,wall_ns))
                f.flush()
                print("finished", run, flush=True)
        for p in children.values():
            p.stdin.close()
            assert p.wait(timeout=10) == 0
    finally:
        for p in children.values():
            if p.poll() is None:
                p.kill()
            p.wait()


def save(path, rows):
    with path.open("w") as f:
        out = csv.DictWriter(f,rows[0].keys(),lineterminator="\n")
        out.writeheader()
        out.writerows(rows)


def summary(folder):
    def read(name):
        with (folder/name).open() as f:
            return list(csv.DictReader(f))
    rows = read("time.csv")
    data = {(int(r["run"]),int(r["file"]),r["mode"]):r for r in rows}
    assert len(data) == len(rows) == 4*43*3
    for i in range(43):
        for mode in modes:
            assert {int(data[j,i,mode]["turn"]) for j in range(1,4)} == {0,1,2}
    parts = {"all":range(43),"large":range(3),"rest":range(3,43),
             "stationarity":[0],"regression":[1],"pcatools":[2]}
    summary = []
    for name,files in parts.items():
        for metric in ("elapsed_ns","thread_ns"):
            times = {m:[sum(int(data[j,i,m][metric]) for i in files)/1e6
                        for j in range(4)] for m in modes}
            row = dict(part=name,metric=metric.removesuffix("_ns")+"_ms")
            def stats(label,values):
                for tag,f in (("first",lambda x:values[0]),("median",median),("min",min),("max",max)):
                    row[label+"_"+tag] = round(f(values[1:]),4)
            for mode,t in times.items():
                stats(mode,t)
            for a,b in (("guard","delta"),("base","delta"),("base","guard")):
                stats(a+"_to_"+b+"_pct",[(y/x-1)*100 for x,y in zip(times[a],times[b])])
            summary.append(row)
    save(folder/"summary.csv",summary)
    alloc = []
    names = None
    for mode in modes:
        r = read(mode+"-alloc.csv")
        series = [row["case"] for row in r]
        assert len(r)==86 and series[:43]==series[43:]
        assert series[:3]==["stationarity","regression","pcatools"]
        assert names is None or series==names
        names=series
        for j in range(2):
            run = r[j*43:j*43+43]
            for part,files in parts.items():
                alloc.append(dict(mode=mode,run=j,part=part,
                    count=sum(int(run[i]["events"]) for i in files),
                    bytes=sum(int(run[i]["units"]) for i in files),
                    live_after=int(run[files[-1]]["live_delta"])))
    save(folder/"allocation.csv",alloc)


if __name__=="__main__":
    if sys.argv[1]=="flatten":
        flatten()
    else:
        folder = Path(sys.argv[2])
        if sys.argv[1]=="run":
            measure(folder,sys.argv[3])
        summary(folder)

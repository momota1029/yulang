"""Check the two apparent slowdowns with process CPU time and sustained execution."""
import csv
import os
import subprocess
import sys
from collections import defaultdict
from pathlib import Path
from statistics import median

answers = {"bank": "5170300", "bytes": "2200"}


def inputs(d, src):
    d.mkdir()
    for name in answers:
        text, tail = (src/(name+".yu")).read_text().split("my a0_ = clock::now()\n")
        result = tail.splitlines()[0]
        assert result in ("say: f 5000", "say: f text")
        (d/(name+".yu")).write_text(text+result+"\n")


def run(d, engines):
    assert len(os.sched_getaffinity(0)) == 1
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow("case engine process trial ns cpu_ns answer".split())
    for i in range(16):
        for name,expected in answers.items():
            for tag in (list(engines) if i%2 == 0 else reversed(engines)):
                output = subprocess.check_output([engines[tag]], cwd=d, timeout=60, text=True,
                    input=name+"\n"+"run\n"*72+"end\n",
                    env=dict(os.environ,YUAMI_CACHE="off",YULANG_CACHE="off"))
                lines = output.splitlines()
                assert len(lines) == 75 and lines[1].startswith("case\tregisters\t")
                for j,line in enumerate(lines[2:-1]):
                    ns,cpu,value = line.split("\t")
                    assert value == expected and int(ns) > 0 and int(cpu) > 0
                    out.writerow([name,tag,i,j,ns,cpu,value])
                sys.stdout.flush()


def report(path):
    data = defaultdict(lambda: defaultdict(list))
    for row in csv.DictReader(path.open()):
        if int(row["trial"]) >= 48:
            for k in ("ns","cpu_ns"):
                data[row["case"],k,row["engine"]][row["process"]].append(int(row[k])/1e6)
    print("case timer engine median_ms min_ms max_ms")
    for key,by_process in sorted(data.items()):
        assert len(by_process)==16 and all(len(v)==24 for v in by_process.values())
        xs = list(map(median, by_process.values()))
        print(*key, *(round(x,6) for x in (median(xs),min(xs),max(xs))))


if __name__ == "__main__":
    d = Path(sys.argv[1]).resolve()
    if len(sys.argv) == 2:
        report(d)
    elif sys.argv[2] == "inputs":
        inputs(d, Path(sys.argv[3]))
    else:
        run(d, {k:Path(v).resolve() for k,v in (a.split("=",1) for a in sys.argv[2:])})

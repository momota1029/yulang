"""Interleaved invocations. Each run constructs its own VM, plan and optional native code."""
import csv
from collections import defaultdict
import os
from pathlib import Path
import random
from statistics import median
import subprocess
import sys


def run(d, engines, rounds):
    assert len(os.sched_getaffinity(0)) == 1
    cases = sorted(d.glob("*.yu"))
    rand = random.Random(245)
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow("case engine pair compile_ns trial ns result steps requests native rollbacks".split())
    for i in range(rounds):
        rand.shuffle(cases)
        for p in cases:
            expected = p.with_suffix(".out").read_text().strip()
            for key in list(engines) if i%2 == 0 else reversed(engines):
                proc = subprocess.run([engines[key],p], capture_output=True, text=True, timeout=120,
                    env=dict(os.environ,YULANG_CACHE="off",YUAMI_CACHE="off"))
                if proc.returncode:
                    raise ValueError(key,p.name,proc.returncode,proc.stderr[:500])
                lines = proc.stdout.splitlines()
                assert len(lines) == 8
                metrics = lines[7].split()
                assert len(metrics) == 4
                for j, row in enumerate(lines[1:7]):
                    ns, answer = row.split()
                    assert answer == expected and int(ns)>0
                    out.writerow([p.stem,key,i,lines[0],j,ns,answer,*metrics])
                sys.stdout.flush()


def report(p):
    group = defaultdict(lambda:defaultdict(list))
    counters = defaultdict(set)
    for row in csv.DictReader(p.open()):
        k = row["case"],row["engine"]
        group[k][int(row["pair"])].append((int(row["compile_ns"])/1e6,int(row["ns"])/1e6))
        counters[k].add(tuple(row[t] for t in ("steps","requests","native","rollbacks","result")))
    print("case engine pairs compile_ms first_ms median_ms min_ms max_ms steps requests native rollbacks result")
    for k,m in sorted(group.items()):
        assert all(len(t)==6 for t in m.values())
        data = [median(v[1] for v in rows[2:]) for rows in m.values()]
        first = median(rows[0][1] for rows in m.values())
        build = median(rows[0][0] for rows in m.values())
        stats, = counters[k]
        print(*k,len(m),*(round(x,6) for x in [build,first,median(data),min(data),max(data)]),*stats)


if __name__ == "__main__":
    p = Path(sys.argv[1]).resolve()
    if len(sys.argv)==2:
        report(p)
    else:
        run(p, {k:Path(v).resolve() for k,v in (arg.split("=",1) for arg in sys.argv[3:])}, int(sys.argv[2]))

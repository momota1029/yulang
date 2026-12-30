"""Compare the 17 external everyday programs and the fold variants, one core."""
from collections import defaultdict
from decimal import Decimal
from pathlib import Path
from statistics import median, geometric_mean
import csv
import hashlib
import os
import random
import subprocess
import sys

daily = "bank bfs bigint bst bytes concat errors evaltree gcd gen harmonic knapsack life log physics route wordcount".split()
def commands(v2, name, builds):
    d = v2/("lv" if name=="mods" else "ev")
    jobs = {key:[str(exe),"run","--depth","65536",name+".yu"] for key,exe in builds.items()}
    if name not in ("physics","mods"):
        jobs["Python"]=["python3","-B","e.py",name]
        if name != "harmonic":
            jobs["Node"]=["node","--stack-size=30000","e.js",name]
    return d, jobs

def run(v2, processes, builds, names):
    assert len(os.sched_getaffinity(0))==1
    rows = csv.writer(sys.stdout,lineterminator="\n")
    rows.writerow(["case","process","engine","trial","ns","result","source"])
    ref = {}
    rng = random.Random(196)
    env = dict(os.environ,YULANG_CACHE="off",YUAMI_CACHE="off",OPENBLAS_NUM_THREADS="1",
               MKL_NUM_THREADS="1",OMP_NUM_THREADS="1",PYTHONDONTWRITEBYTECODE="1")
    for rep in range(processes):
        rng.shuffle(names)
        for name in names:
            root, cmds = commands(v2, name, builds)
            order = list(cmds)
            if rep%2:
                order.reverse()
            for engine in order:
                command = cmds[engine]
                p = subprocess.run(command,cwd=root,env=env,timeout=100,text=True,capture_output=True)
                if p.returncode:
                    raise ValueError((name,engine,p.stderr[:500]))
                source = "e.js" if engine=="Node" else "e.py" if engine=="Python" else name+".yu"
                stamp = hashlib.sha256((root/source).read_bytes()).hexdigest()
                lines = p.stdout.splitlines()
                keys = (root/"mods.txt").read_text().splitlines() if name=="mods" else [name]
                trials = 4 if name=="mods" else 6
                assert len(lines)==2*len(keys)*trials,(engine,name,len(lines),lines[:4])
                it = iter(lines)
                for key in keys:
                    for i in range(trials):
                        result, ns = next(it), int(next(it))
                        expected = ref.setdefault(key,result)
                        if result != expected:
                            if key=="harmonic":
                                assert float(result).hex()==float(expected).hex(),(key,expected,result)
                            else:
                                assert Decimal(result)==Decimal(expected),(key,expected,result,engine)
                        assert ns>0
                        rows.writerow([key,rep,engine,i,ns,result,stamp])
                sys.stdout.flush()

def report(path):
    data = defaultdict(lambda:defaultdict(lambda:defaultdict(list)))
    for r in csv.DictReader(path.open()):
        if int(r["trial"]) < (2 if r["case"] in daily else 1):
            continue
        data[r["case"]][r["engine"]][r["process"]].append(int(r["ns"])/1e6)
    keys = sorted(set(k for group in data.values() for k in group))
    print("case engine processes median_ms min_ms max_ms")
    ratios = defaultdict(list)
    for c,group in sorted(data.items()):
        values = {}
        for k,ds in sorted(group.items()):
            xs=list(map(median,ds.values()))
            values[k]=median(xs)
            print(c,k,len(xs),*(round(v,6) for v in [values[k],min(xs),max(xs)]))
        for k in keys:
            if k in ("Python","Node") or k not in values:
                continue
            for other in ("Python","Node"):
                if other in values:
                    ratios[k,other].append(values[k]/values[other])
    for (k,other),xs in sorted(ratios.items()):
        print("geomean",k,other,len(xs),round(geometric_mean(xs),4))

if __name__ == "__main__":
    if len(sys.argv)==2:
        report(Path(sys.argv[1]))
    else:
        names=(daily+["mods"] if sys.argv[3]=="all" else sys.argv[3].split(","))
        builds={k:Path(v).absolute() for k,v in (s.split("=",1) for s in sys.argv[4:])}
        run(Path(sys.argv[1]),int(sys.argv[2]),builds,names)

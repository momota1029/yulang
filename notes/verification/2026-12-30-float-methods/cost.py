"""Paired runs of the external 2026-12-30 benchmark sources. Input preparation is untimed."""
import csv
import math
import os
import random
import subprocess
import sys
from collections import defaultdict
from pathlib import Path
from statistics import median

def bench(v2, n, previous, plain, jit, python):
    assert n%2==0 and len(os.sched_getaffinity(0))==1
    env = dict(os.environ, YULANG_CACHE="off",YUAMI_CACHE="off", OMP_NUM_THREADS="1",
               OPENBLAS_NUM_THREADS="1",MKL_NUM_THREADS="1",PYTHONDONTWRITEBYTECODE="1")
    csvout = csv.writer(sys.stdout,lineterminator="\n")
    csvout.writerow(["case","engine","process","trial","ns","result"])
    seed = random.Random(195)
    for rep in range(n):
        names=["glmparts","p08","p17"]
        seed.shuffle(names)
        for name in names:
            cases = [(name,8)]
            d=v2/"st"
            commands = [(k,[exe,name+".yu"]) for k,exe in [("before",previous),("plain",plain),("jit",jit)]]
            if name=="glmparts":
                cases = [(k,2) for k in ("exponential","log1p","root","sigmoid")]
                d=v2/"sc"
            else:
                commands += [("R",["Rscript","--vanilla",name+".R"]),
                             ("SciPy" if name=="p08" else "NumPy",[python,"-B",name+".py"])]
            if rep%2:
                commands.reverse()
            for engine,cmd in commands:
                p = subprocess.run(cmd,cwd=d,env=env,timeout=180,text=True,capture_output=True)
                if p.returncode:
                    raise ValueError((cmd,p.stderr[-360:]))
                lines=[s.strip() for s in p.stdout.splitlines() if s.strip()]
                assert len(lines)==16,(cmd,len(lines))
                pairs=iter(lines)
                for case,trials in cases:
                    for i in range(trials):
                        val,ns=next(pairs),float(next(pairs))
                        assert ns>0 and math.isfinite(float(val)),(case,val,ns)
                        csvout.writerow([case,engine,rep,i,ns,val])
                sys.stdout.flush()

def report(path):
    times = defaultdict(lambda:defaultdict(list))
    values = defaultdict(set)
    for r in csv.DictReader(path.open()):
        if int(r["trial"])==0:
            continue
        key=(r["case"],r["engine"])
        times[key][r["process"]].append(float(r["ns"])/1e6)
        values[key].add(float(r["result"]))
    print("case engine n median_ms min_ms max_ms result")
    for (name,engine),reps in sorted(times.items()):
        xs=list(map(median,reps.values()))
        [val] = values[name,engine]
        if engine=="jit":
            assert values[name,"plain"]=={val}
        if name=="p08":
            [ref] = values[name,"R"]
            assert math.isclose(ref,val,rel_tol=5e-14)
        elif name=="p17":
            assert val==0
        print(name,engine,len(xs),*(round(x,6) for x in (median(xs),min(xs),max(xs))),val)

if __name__=="__main__":
    if len(sys.argv)==2:
        report(Path(sys.argv[1]))
    else:
        bench(Path(sys.argv[1]),int(sys.argv[2]),*[Path(s).absolute() for s in sys.argv[3:]])

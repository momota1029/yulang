"""Keep one Prelude per worker, preserving file order and reversing the order of modes."""
from pathlib import Path
import csv
import os
import subprocess
import sys

# Same rotation as the boundary experiment.
modes = ("main", "split", "meter")

def order(run, file):
    k=(run+file)%3
    seq=modes if file%2==0 else modes[::-1]
    return seq[k:]+seq[:k]

def measure(p,cpu):
    workers={}
    try:
        with (p/"profile.log").open("w") as log, (p/"time.csv").open("w") as data:
            for mode in modes:
                binary=p/("bench/base" if mode=="main" else "meter/test")
                env=dict(os.environ)
                if mode=="meter":
                    env["YU_LIFETIME"]="1"
                proc=subprocess.Popen(["taskset","-c",cpu,binary],stdin=subprocess.PIPE,
                    stdout=subprocess.PIPE,stderr=log if mode=="meter" else None,text=True,env=env)
                workers[mode]=proc
                assert proc.stdout.readline().strip()=="ready"
            out=csv.writer(data,lineterminator="\n")
            out.writerow(("run","file","turn","mode","thread_ns","elapsed_ns"))
            for run in range(6):
                for i in range(43):
                    for turn,mode in enumerate(order(run,i)):
                        proc=workers[mode]
                        print(i,1,file=proc.stdin,flush=True)
                        thread,wall=map(int,proc.stdout.readline().split())
                        out.writerow((run,i,turn,mode,thread,wall))
                data.flush()
                print("finished",run,flush=True)
                if run==3:
                    with (p/"time.csv").open() as f:
                        rows=list(csv.DictReader(f))
                    if not noisy(rows):
                        break
            for proc in workers.values():
                proc.stdin.close()
                assert proc.wait(timeout=10)==0
    finally:
        for proc in workers.values():
            if proc.poll() is None:
                proc.kill()
            proc.wait()

def noisy(rows):
    from statistics import median
    def cost(m,j):
        return sum(int(r["elapsed_ns"]) for r in rows if r["mode"]==m and int(r["run"])==j)
    overhead=[100*(cost("meter",j)/cost("split",j)-1) for j in range(1,4)]
    return abs(median(overhead))<=10 or max(overhead)-min(overhead)>10

if __name__=="__main__":
    measure(Path(sys.argv[1]),sys.argv[2])

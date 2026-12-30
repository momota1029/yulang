"""Match the process layout of the everyday comparison for the 40 disks."""
from pathlib import Path
import csv
from statistics import median
import os
import sys
import subprocess

def run(v2,root,*builds):
    env=dict(os.environ,YUAMI_CACHE="off",YULANG_CACHE="off")
    assert len(os.sched_getaffinity(0))==1
    jobs=[("Python", [sys.executable,"-B",Path(__file__).with_name("reference.py")]),
          ("Node", ["node",Path(__file__).with_name("reference.cjs")])]
    for opt in builds:
        name,exe=opt.split("=",1)
        jobs.append((name,[exe,"run","--depth","65536",v2/"ev"/"physics.yu"]))
    root.mkdir()
    by_name={name:[] for name,_ in jobs}
    with (root/"runs.csv").open("w") as file:
        writer=csv.writer(file,lineterminator="\n")
        writer.writerow(["name","process","trial","result","ns"])
        result=None
        for rep in range(12):
            for name,cmd in jobs if rep%2==0 else reversed(jobs):
                p=subprocess.run(cmd,capture_output=True,env=env,check=True,timeout=60,text=True)
                lines=p.stdout.splitlines()
                assert len(lines)==12
                times=[]
                for trial in range(6):
                    ans,ns=lines[2*trial:2*trial+2]
                    bits=float(ans).hex()
                    if result is None:
                        result=bits
                    assert result==bits and int(ns)>0
                    writer.writerow([name,rep,trial,ans,ns])
                    times.append(int(ns)*1e-6)
                by_name[name].append(median(times[2:]))
    with (root/"summary.csv").open("w") as file:
        writer=csv.writer(file,lineterminator="\n")
        writer.writerow(["name","median_ms","min_ms","max_ms","binary64"])
        for name,values in by_name.items():
            writer.writerow([name,median(values),min(values),max(values),result])

if __name__=="__main__":
    run(Path(sys.argv[1]),Path(sys.argv[2]),*sys.argv[3:])

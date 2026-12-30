"""Time the solves used for receiver selection, independently of PDF output."""
from collections import defaultdict
import csv
from hashlib import sha256
import os
from pathlib import Path
from statistics import median
import subprocess
import sys

def run(root, folder, src, before, after, names, rounds):
    assert len(os.sched_getaffinity(0))==1
    root.mkdir()
    env = dict(os.environ, SOURCE_DATE_EPOCH="1800000000",YUAMI_CACHE="off",YULANG_CACHE="off",
               XDG_CACHE_HOME=str(root/"cache"))
    (root/"cache").mkdir(mode=0o700)
    lib = [(str(f.relative_to(src)),f.read_bytes()) for f in (src/"lib").rglob("*.yu")]
    totals = csv.writer(sys.stdout,lineterminator="\n")
    totals.writerow(["case","phase","calls","components","sum_us","min_us","max_us","digest"])
    detail = csv.writer((root/"detail.csv").open("w"),lineterminator="\n")
    detail.writerow(("case phase file line calls median_us start end ports pending products lists "
                     "infix pending_calls defaults operators writes elements joins dots names "
                     "subscripts receivers positions reads keys").split())
    for name in names:
        d = root/name
        d.mkdir()
        pdf = name not in ("anova","bayes")
        source = (folder/name/"article.yu" if pdf else src/"examples"/"stats"/(name+".yu"))
        (d/source.name).write_bytes(source.read_bytes())
        modules = lib + [(source.name,source.read_bytes())]
        def once(version, k):
            dest = d/f"{k}.pdf"
            args = [version,source.name,"-o",dest] if pdf else [version,"--print-roots",source.name]
            proc = subprocess.run(args,cwd=d,capture_output=True,env=env,timeout=120)
            stderr = proc.stderr.decode().splitlines()
            log = [ln.split(" ") for ln in stderr if ln.startswith("solve_work ")]
            err = [ln for ln in stderr if not ln.startswith("solve_work ")]
            assert proc.returncode==0,(name,err[:3])
            return (proc.stdout,err,dest.read_bytes() if pdf else b""),log
        ref,_ = once(before,-1)
        digest = sha256(ref[2] if pdf else ref[0]).hexdigest()
        groups={}
        counts={}
        times=defaultdict(list)
        for k in range(rounds+1):
            value,log = once(after,k)
            assert value==ref and log
            sample = defaultdict(int)
            seen = defaultdict(int)
            for _,phase,a,b,ns,code,*features in log:
                assert len(features)==18,(name,features)
                key=(phase,int(a),int(b),code,*features)
                sample[key]+=int(ns)
                seen[key]+=1
            if not k:
                groups = {key:[] for key in seen}
                counts = seen
            else:
                for kind in ("scc","probe","final"):
                    times[kind].append(sum(v for key,v in sample.items() if key[0]==kind))
                assert seen==counts, (name,"counts changed")
                for key in sample:
                    groups[key].append(sample[key])
        for phase,values in times.items():
            components={(key[1],key[2],key[3]) for key in groups if key[0]==phase}
            calls=sum(c for key,c in counts.items() if key[0]==phase)
            totals.writerow([name,phase,calls,len(components),
                             *(round(fn(values)/1000,1) for fn in (median,min,max)),digest])
        def location(key):
            phase,a,b,code,*feat = key
            if code=="-": return "entry",0
            raw=bytes.fromhex(code)
            hits=[(n,s.count(b"\n",0,a)+1) for n,s in modules if len(s)>=b and s[a:a+len(raw)]==raw]
            return hits[0] if len(hits)==1 else ("ambiguous" if hits else "unknown",0)
        for key in sorted(groups,key=lambda x:(x[0],-median(groups[x]))):
            phase,a,b,code,*feat=key
            detail.writerow([name,phase,*location(key),counts[key],round(median(groups[key])/1000,1),a,b,*feat])
        sys.stdout.flush()

if __name__=="__main__":
    run(*(Path(s).resolve() for s in sys.argv[1:6]),sys.argv[6].split(","),int(sys.argv[7]))

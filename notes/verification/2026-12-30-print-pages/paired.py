"""Compare two native CLI variants, counting per-process CPU, faults and peak RSS."""
import csv
from hashlib import sha256
import os
from pathlib import Path
import random
import statistics as st
import subprocess
import sys
from time import monotonic_ns

cases = ("short","paper","math","long")
modes = ("same","edit","cold","off")
commands = ("anova","bayes","sum")

def run(root, inputs, repo, before, after, selection, rounds, change):
    assert len(os.sched_getaffinity(0)) == 1 and rounds % 2 == 0
    assert change in ("env","binary","always")
    root.mkdir()
    stats = repo / "examples/stats"
    for name in commands:
        text = ("say: (1..10000).fold 0 (\\x n -> x+n)\n" if name=="sum" else
                (stats / f"{name}.yu").read_text())
        (root / f"{name}.yu").write_text(text)
    rng = random.Random(169)
    jobs = []
    if selection in ("all","print","warm","cold","edit"):
        for name in cases:
            for mode in modes:
                if selection in ("all","print") or mode == selection or (
                        selection=="warm" and mode in ("same","edit")):
                    jobs.append((name,mode))
    if selection in ("all","other"):
        jobs.extend((name,"off") for name in commands)
    assert jobs
    output=csv.writer(sys.stdout,lineterminator="\n")
    output.writerow(["case","mode","trial","order","variant","wall_ns","user_us","system_us","max_rss_kib","minor","major","answer","saved"])
    gold={}
    stamp=10**18

    def one(name,mode,k,side,order):
        folder=root / name / mode / side
        folder.mkdir(parents=True,exist_ok=True)
        dest=folder/"page.pdf"
        cli=before if side=="A" else after
        cache=folder / (f"empty-{k}" if mode=="cold" else "private")
        cache.mkdir(mode=0o700, exist_ok=True)
        env=dict(os.environ, XDG_CACHE_HOME=str(cache), SOURCE_DATE_EPOCH="1800000000")
        for key in ("MIMALLOC_ALLOW_THP","MIMALLOC_PURGE_DELAY","YUAMI_CACHE","YULANG_CACHE"):
            env.pop(key,None)
        if mode=="off":
            env.update(YULANG_CACHE="off",YUAMI_CACHE="off")
        if change=="env" and side=="B":
            env["MIMALLOC_ALLOW_THP"]="0"
        if change=="always":
            env["MIMALLOC_ALLOW_THP"]="0"
        if name in cases:
            text=(inputs/name/"article.yu").read_text()
            if k<0:
                text=text.replace("Notes on intervals","Proof of intervals")
            source=folder/"article.yu"
            source.write_text(text)
            os.utime(source,ns=(stamp,stamp))
            dest.unlink(missing_ok=True)
            args=[cli,"article.yu","-o",dest]
        else:
            args=[cli,root/(name+".yu")]
        with (folder/"stdout").open("wb") as out, (folder/"stderr").open("wb") as err:
            start=monotonic_ns()
            p=subprocess.Popen(args,cwd=folder,env=env,stdout=out,stderr=err)
            pid,status,meter=os.wait4(p.pid,0)
            elapsed=monotonic_ns()-start
            p.returncode=os.waitstatus_to_exitcode(status)
        stdout=(folder/"stdout").read_bytes()
        stderr=(folder/"stderr").read_bytes()
        if p.returncode or (name in cases and not dest.exists()):
            sys.stderr.buffer.write(stderr[:1000])
            raise ValueError((name,mode,k,side,p.returncode,stdout[:100]))
        blob=dest.read_bytes() if name in cases else stdout
        if name in cases and k>=0:
            assert blob==(inputs/name/"Main-default.pdf").read_bytes(),name
        if k>=0:
            assert gold.setdefault(name,(blob,stdout,stderr))==(blob,stdout,stderr)
        files=list(cache.rglob("*.yuc"))
        if mode=="off":
            assert not files
        else:
            image,=files
            assert (image.stat().st_mtime_ns==stamp)==(mode=="edit" and k>=0 or mode=="same" and k>0)
            os.utime(image,ns=(stamp,stamp))
        if k>=0:
            output.writerow([name,mode,k,order,side,elapsed,round(meter.ru_utime*1e6),
                             round(meter.ru_stime*1e6),meter.ru_maxrss,meter.ru_minflt,
                             meter.ru_majflt,sha256(blob).hexdigest(),image.stat().st_size if files else 0])
            sys.stdout.flush()

    for name,mode in jobs:
        if mode=="edit":
            for side in "AB": one(name,mode,-1,side,0)
    starts={j:rng.randrange(2) for j in jobs}
    for k in range(rounds+1):
        rng.shuffle(jobs)
        for job in jobs:
            for pos,side in enumerate("AB" if (starts[job]+k)%2 else "BA"):
                one(*job,k,side,pos)

def show(path):
    with path.open() as f:
        rows=[r for r in csv.DictReader(f) if int(r["trial"])>0]
    print("case mode n A_ms B_ms A_user B_user A_sys B_sys A_rss B_rss A_minor B_minor wins median_pct")
    for case,mode in sorted(set((r["case"],r["mode"]) for r in rows)):
        pairs=[[r for r in rows if r["case"]==case and r["mode"]==mode and r["variant"]==x] for x in "AB"]
        n=len(pairs[0])
        assert n==len(pairs[1]) and n%2==0
        assert [sum(int(r["order"]) for r in side) for side in pairs]==[n//2]*2
        values=[]
        for k,unit in (("wall_ns",1e6),("user_us",1e3),("system_us",1e3),("max_rss_kib",1024),("minor",1)):
            for side in pairs:
                values.append(round(st.median(int(r[k])/unit for r in side),3))
        diffs=[100*(int(b["wall_ns"])/int(a["wall_ns"])-1) for a,b in zip(*pairs,strict=True)]
        print(case,mode,n,*values,sum(d<0 for d in diffs),round(st.median(diffs),2))

if __name__=="__main__":
    if len(sys.argv)==2:
        show(Path(sys.argv[1]))
    else:
        run(*(Path(a).resolve() for a in sys.argv[1:6]),sys.argv[6],int(sys.argv[7]),sys.argv[8])

"""Keep actual cuts in order. Match candidate bodies to the earlier 745 by site."""
from collections import Counter
import csv
from pathlib import Path
import sys

from timing import write

prior = Path(__file__).resolve().parent.parent/"2027-01-02-inference-transfer"


def targets():
    with (prior/"causes.csv").open() as a,(prior/"positions.csv").open() as b:
        groups = [set() for _ in range(3)]
        for r,s in zip(csv.DictReader(a),csv.DictReader(b),strict=True):
            assert r["index"]==s["index"]
            if int(r["file"])<3:
                groups[int(r["file"])].add((s["module"], int(s["start"]),int(s["end"])))
    assert list(map(len,groups))==[312,312,111]
    return groups


def read(path,sites):
    with path.open() as f:
        for line in f:
            op,*a=line.split()
            if op=="case":
                p,i=map(int,a)
                assert p==0
                cut=None
                current=None
                counts=Counter()
            elif op=="cut":
                step,at,n,refs,origins,old,mask=map(int,a)
                cut=dict(file=i,step=step,at=at,n=n,refs=refs,origins=origins,old=old,mask=mask)
                counts["cuts"]+=1
                counts["prior"]+=old
                counts["matched"]+=int(mask==31)
                counts["blocked"]+=int(old and mask!=31)
                yield "cut",cut
            elif op=="different":
                cut["origin_prefix"],cut["old_len"],cut["new_len"]=map(int,a)
            elif op=="difference":
                counts["debug_diff"]+=1
            elif op=="safe":
                plain, allowed, sticky=map(int,a)
            elif op=="skip":
                counts["mixed"]+=1
            elif op=="job":
                file=a[0]
                start,end,capture,eligible,known,missing,reads,unmapped,empty,stored,found=map(int,a[1:])
                counts["solved"]+=1
                counts["captured"]+=capture
                current=None
                if (file,start,end) in sites[i%3]:
                    current=dict(file=i,step=step,module=file,start=start,end=end,eligible=eligible,
                                 known=known,missing=missing,reads=reads,unknown=unmapped,empty=empty,
                                 stored=stored,found=found)
                    yield "job",current
                    assert capture
                    counts["target"]+=1
                    counts["eligible"]+=eligible
                    counts["known"]+=known
                    counts["missing"]+=missing
                    counts["reads"]+=reads
                    counts["unmapped"]+=unmapped
                    counts["empty"]+=empty
                    counts["stored"]+=stored
                    counts["found"]+=found
            elif op=="guard":
                code,capture=map(int,a[:2])
                if len(a)>2:
                    module,start,end,sticky=a[2:]
                    if (module,int(start),int(end)) in sites[i%3]:
                        assert capture
                        yield "choice",dict(file=i,step=step,module=module,start=int(start),
                                            end=int(end),code=code,sticky=int(sticky))
                counts["old_answer"]+=1
                counts["hit"]+=int(code==0)
                if capture:
                    counts["candidates"]+=1
                    counts["why"+str(code)]+=1
            elif op=="compare":
                capture,mask,supported,refs,eligible=map(int,a)
                if current is not None:
                    current["comparison"]=mask
                if capture:
                    counts["pairs"]+=1
                    counts["supported"]+=supported
                    counts["equal"]+=int(mask==127)
                    for j,name in enumerate(("body","inputs","values","captures","output","plans","flags")):
                        counts[name]+=int(bool(mask & (1<<j)))
            elif op=="done":
                yield "case",dict(file=i,**counts)
            else:
                raise ValueError(line)


def main(folder):
    cases=[]
    cuts=[]
    sites=targets()
    jobs={}
    decisions={}
    for mode in ("audit","guard"):
        for kind,record in read(folder/(mode+".events"),sites):
            if kind=="job" and mode=="audit" or kind=="choice" and mode=="guard":
                target=jobs if kind=="job" else decisions
                key=tuple(record[x] for x in ("file","step","module","start","end"))
                assert key not in target
                target[key]=record
            if kind in ("case","cut"):
                record["mode"]=mode
                (cases if kind=="case" else cuts).append(record)
    assert [x["file"] for x in cases]==list(range(6))*2
    assert decisions.keys() <= jobs.keys()
    for key,r in jobs.items():
        decision=decisions.get(key)
        r.setdefault("comparison",-1)
        for field in ("code","sticky"):
            r[field]=decision[field] if decision else -1
    write(folder/"sites.csv",list(jobs.values()))
    for name,record in (("cases",cases),("cuts",cuts)):
        fields=list(dict.fromkeys(k for r in record for k in r))
        write(folder/(name+".csv"),[{k:r.get(k,0) for k in fields} for r in record])


def summarize(folder):
    sites=targets()
    with (folder/"sites.csv").open() as f:
        jobs=[{k:(v if k=="module" else int(v)) for k,v in r.items()} for r in csv.DictReader(f)]
    # Use the previous, separately timed serial profile to estimate work hit.
    with (prior.parent/"2027-01-02-inference-ready/jobs.csv").open() as f:
        samples=list(csv.DictReader(f))
    times={}
    with (prior/"positions.csv").open() as f:
        for r in csv.DictReader(f):
            sample=samples[int(r["index"])]
            if int(sample["file"]) >= 3:
                continue
            key=(3*(int(sample["pass_id"])-1)+int(sample["file"]), r["module"],int(r["start"]),int(r["end"]))
            assert key not in times
            times[key]=[int(sample["t"+str(i)]) for i in (1,2,3)]
    def measured(rows):
        durations=[times[r["file"],r["module"],r["start"],r["end"]] for r in rows]
        return sorted(sum(t[i] for t in durations) for i in range(3))
    with (folder/"cases.csv").open() as f:
        cases=list(csv.DictReader(f))
    with (folder/"cuts.csv").open() as f:
        cuts=list(csv.DictReader(f))
    for c in cases:
        cs=[s for s in cuts if (s["mode"],s["file"])==(c["mode"],c["file"])]
        assert [int(s["step"]) for s in cs]==list(range(int(c["cuts"])))
        assert sum(int(r["mask"])==31 for r in cs)==int(c["matched"])
    totals=[]
    for i in range(6):
        subset=[r for r in jobs if r["file"]==i]
        source={(r["module"],r["start"],r["end"]) for r in subset}
        assert len(subset)==len(source) and source <= sites[i%3]
        assert len(subset)==int(cases[i]["target"])
        hits=[r for r in subset if r["code"]==0]
        why=Counter(r["code"] for r in subset)
        compared=[r for r in subset if r["comparison"]>=0]
        low,med,high=measured(hits)
        totals.append(dict(file=i,total=len(sites[i%3]),observed=len(subset),
                           compared=len(compared),matched=sum(r["comparison"]==127 for r in compared),
                           hits=len(hits),sticky=sum(r["sticky"]!=0 for r in hits),
                           hits_matched=sum(r["comparison"]==127 for r in hits),
                           hit_ns=med,low=low,high=high,
                           **{f"why{k}":why[k] for k in range(1,8)},
                           **{k:sum(bool(r["comparison"] & (1<<j)) for r in compared)
                              for j,k in enumerate(("body","inputs","values","captures","output","plans","flags"))}))
    write(folder/"targets.csv",totals)


if __name__=="__main__":
    folder=Path(sys.argv[1])
    if (folder/"audit.events").exists():
        main(folder)
    summarize(folder)

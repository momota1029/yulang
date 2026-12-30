"""Compare complete source text, body offsets and current in-group edges.
Counts are observations only. They cannot authorize reusing a type or a plan.
"""
from pathlib import Path
from collections import Counter
import sys

def read(path):
    files={}
    entries=Counter()
    cuts=Counter()
    phase=None
    for line in path.open():
        parts=line.rstrip("\n").split("\t")
        if parts[0]=="phase":
            phase=parts[1]
        if parts[0]=="group" and phase is not None:
            cuts[phase]+=1
        if parts[0]=="file":
            files[parts[1]]=parts[2]
        if parts[0]=="part" and phase is not None:
            def key(item):
                source,loc=item.split(":")
                return files[source],loc
            def edges(row):
                a,b=row.split(">")
                return key(a),tuple(key(v) for v in b.split(",") if v)
            obs=tuple(edges(row) for row in parts[2].split(";"))
            entries[phase,parts[1],obs]+=1
    return entries,cuts

d=Path(sys.argv[1])
data={}
print("file phase groups candidate other open")
for label in ["en","en-full","ja","ja-full"]:
    data[label],cuts=read(d/(label+".log"))
    for phase in cuts:
        counts=Counter()
        for (kind,status,_),v in data[label].items():
            if kind==phase:
                counts[status]+=v
        print(label,phase,cuts[phase],*(counts[k] for k in ["candidate","other","open"]))
print("first second phase candidates_in_both")
for a,b in [("en","en-full"),("ja","ja-full"),("en","ja"),("en-full","ja-full")]:
    common=data[a]&data[b]
    for phase in ["header","ready","deferred"]:
        n=sum(v for (stage,tag,_),v in common.items() if stage==phase and tag=="candidate")
        print(a,b,phase,n)

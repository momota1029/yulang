"""Independent S5 observations from the fixed Rust parse_file ROW archive."""
from pathlib import Path
import json,re,sys
src,records,lean,receipt=map(Path,sys.argv[1:])
tab={}
for line in records.read_text().splitlines():
    a=line.split("\t")
    if a[0]!="ROW":
        continue
    _,name,j,kind,st,en,rst,ren,words=a
    assert (st,en)==(rst,ren)
    words=[bytes.fromhex(k).decode() for k in words.split(",")]
    tab.setdefault(name,[]).append((int(j),kind,int(st),int(en),words))
assert set(tab)=={p.name for p in src.glob("*.yu")}
stats=dict(files=len(tab),bytes=0,calls=0,seats=0,none=0,one=0,many=0,same_role_many=0,multi_role_many=0)
cases=[]
lit=lambda x:json.dumps(x,ensure_ascii=False)
def arr(xs):return "["+",".join(xs)+"]"
for name,rows in sorted(tab.items()):
    data=(src/name).read_bytes()
    stats["bytes"]+=len(data)
    assert [r[0] for r in rows]==list(range(len(rows)))
    roles={}
    impls=[]
    calls=[]
    for pos,kind,lo,hi,w in rows:
        text=data[lo:hi].decode()
        if kind=="role":
            hit=re.search(r"(?m)^    our (\w+)\.(\w+):",text)
            assert hit and hit.groups()==tuple(w[-3:-1]) and w[0] not in roles
            roles[w[0]]=(pos,w[-2])
        if kind=="impl":
            head=text.splitlines()[0]
            hit=re.fullmatch(r"impl (\w+) (\(list '\w+\)|\w+):",head)
            m=re.search(r"(?m)^    our (\w+)\.(\w+) (\w+) = ",text)
            assert hit and m and hit[1]==w[0] and m.groups()==tuple(w[-4:-1]),(name,head,w)
            islist=hit[2].startswith("(list ")
            assert (w[1]=="list")==islist
            impls.append((pos,w[0],w[-3],islist))
        if kind=="call":
            m=re.search(r"\]\.(\w+) \(\)$",text)
            assert m and m[1]==w[-1]
            calls.append((pos,w[-1]))
    for q,method in calls:
        seats=[]
        for ordinal,(i,n,m,islist) in enumerate(impls):
            rid,declared=roles[n]
            assert declared==m
            if islist and declared==method:
                seats.append((rid,i,ordinal))
        assert all(a[2]<b[2] for a,b in zip(seats,seats[1:]))
        stats["calls"]+=1
        stats["seats"]+=len(seats)
        stats["none" if not seats else "one" if len(seats)==1 else "many"]+=1
        if len(seats)>1:
            stats["same_role_many" if len(set(a[0] for a in seats))==1 else "multi_role_many"]+=1
        cases.append((name,data.decode(),q,arr(f"⟨{a},{b},{c}⟩" for a,b,c in seats)))
head="""import Yulang.GeneralDeclarativeI65I74SurfaceA2S5Actual602
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Corpus602
open S5
structure Fixture where
  name : String
  text : String
  call : Nat
  expected : List Seat
"""
body="\n".join(f"def c{i} : Fixture := ⟨{lit(n)},{lit(d)},{q},{s}⟩" for i,(n,d,q,s) in enumerate(cases))
outside=arr("("+lit(p.name)+","+lit(p.read_text())+")" for p in sorted((src.parent/"negative-fixtures").glob("*.yu")))
lean.write_text(head+body+"\ndef cases := "+arr(f"c{i}" for i in range(len(cases)))+
    "\ndef outside : List (String × String) := "+outside+
    "\nend Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Corpus602\n")
receipt.write_text(json.dumps(stats,sort_keys=True,indent=2)+"\n")
print(json.dumps(stats,sort_keys=True))

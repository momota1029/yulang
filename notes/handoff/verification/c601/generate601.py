"""Build independent S4 obligations from the fixed production Rust CST archive.
The resulting records contain original byte ranges, names, tags and pre-write
bounds only, not Lean's model, solver cache or any selection result.
"""
import hashlib
import json
import sys
from pathlib import Path

src, records, lean_out, report = map(Path, sys.argv[1:])
by_file = {}
for line in records.read_text().split("\n"):
    a = line.split("\t")
    if a[0] != "ROW":
        continue
    _, f, j, kind, lo, hi, rawlo, rawhi, words = a
    row = (int(j),kind,int(lo),int(hi),[bytes.fromhex(w).decode() for w in words.split(",")])
    assert (lo,hi) == (rawlo,rawhi)
    by_file.setdefault(f, []).append(row)

def label(v):
    n=0
    for b in v.encode():
        n=257*n+b+1
    return n

def lit(x):
    return json.dumps(x,ensure_ascii=False)

def lst(xs):
    return "["+",".join(xs)+"]"

def rec_origin(k,w,byte,lo,hi):
    name,param,annotation,tag,callee,arg=w
    assert annotation=="int" and callee==name and arg==param
    a=byte.index(b"{",lo,hi)
    assert byte[a:hi].decode()=="{"+tag+": "+callee+" "+arg+"}"
    return f"({k},⟨{lit(name)},{lit(param)},⟨{a},{hi}⟩,{lit(tag)},{lit(callee)},{lit(arg)}⟩)"

assert set(by_file)=={p.name for p in src.glob("*.yu")}
cases=[]
stats=dict(files=0,bytes=0,calls=0,named=0,recursive=0,rec_roster_entries=0,raw_edges=0)
for f,rows in sorted(by_file.items()):
    raw=(src/f).read_bytes()
    assert [k for k,*_ in rows]==list(range(len(rows)))
    recs={w[0]:(k,w,rec_origin(k,w,raw,lo,hi)) for k,ty,lo,hi,w in rows if ty=="recursive"}
    enum={(w[0],w[1]):k for k,ty,lo,hi,w in rows if ty=="enum"}
    stats["files"]+=1
    stats["bytes"]+=len(raw)
    for q,ty,lo,hi,w in rows:
        if ty!="call":
            continue
        name,x,y,meth=w
        is_enum=b"::" in raw[lo:hi].split(b"]")[0]
        edges=[f"({4*k+1},{4*k})" for k,*_ in recs.values()]
        if is_enum:
            chosen=f"(.named {enum[(x,y)]} {lit(x)} {lit(y)})"
            stats["named"]+=1
        else:
            k,r,render=recs[x]
            assert k<q, (q,k,f)
            edges += [f"({4*k},{4*q+3})",f"({4*q+3},{4*k})"]
            chosen=f"(.recursive {k} "+render.split(",",1)[1].removesuffix(")")+")"
            stats["recursive"]+=1
        slotlist=lst(str(k) for k,kind,*_ in rows if kind!="call")
        recsText=lst(r for _,_,r in recs.values())
        cases.append((f,raw.decode(),q,recsText,chosen,lst(edges),slotlist,lst(str(k) for k,kind,*_ in rows if kind=="impl")))
        stats["calls"]+=1
        stats["rec_roster_entries"]+=len(recs)
        stats["raw_edges"]+=len(edges)

header="""import Yulang.GeneralDeclarativeI65I74SurfaceA2S4Execute601
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S4.Corpus601
open SurfaceA1Goal570 (RecBinder)
structure Fixture where
  name : String
  original : String
  call : Nat
  roster : List (Nat × RecBinder)
  item : ItemOrigin
  edges : List (Nat × Nat)
  invalid : List Nat
  implSources : List Nat
"""
body="\n".join(f"def c{i} : Fixture := ⟨{lit(f)},{lit(s)},{q},{rs},{act},{es},{inv},{impls}⟩"
               for i,(f,s,q,rs,act,es,inv,impls) in enumerate(cases))
end="\ndef cases : List Fixture := ["+",".join(f"c{i}" for i in range(len(cases)))+"]\n"
neg="\ndef outside : List (String × String) := "+lst("("+lit(x.name)+","+lit(x.read_text())+")" for x in sorted((src.parent/"negative-fixtures").glob("*.yu")))+"\n"
lean_out.write_text(header+body+end+neg+"end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S4.Corpus601\n")
report.write_text(json.dumps(stats,sort_keys=True,indent=2)+"\n")
print(json.dumps(stats,sort_keys=True))

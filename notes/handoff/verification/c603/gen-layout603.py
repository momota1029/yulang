"""Independent call/recursive-field ownership from fixed Rust ROWs and UTF-8 bytes."""
from pathlib import Path
import json,sys
src,archive,result,receipt=map(Path,sys.argv[1:])
by={}
for line in archive.read_text().splitlines():
    a=line.split("\t")
    if a[0]!="ROW":continue
    _,f,j,k,lo,hi,rlo,rhi,words=a
    assert (lo,hi)==(rlo,rhi)
    by.setdefault(f,[]).append((int(j),k,int(lo),int(hi),[bytes.fromhex(t).decode() for t in words.split(",")]))
jstr=lambda x:json.dumps(x,ensure_ascii=False)
cases=[]
counts=dict(files=len(by),calls=0,named=0,recursive=0,written_rows=0,aliased=0,unaliased=0)
for f,rows in sorted(by.items()):
    raw=(src/f).read_bytes()
    all_rec={}
    for i,kind,lo,hi,w in rows:
        if kind!="recursive":continue
        name,param,ty,label,callee,arg=w
        assert ty=="int" and callee==name and arg==param
        assert raw[lo:hi].decode().endswith("{"+label+": "+callee+" "+arg+"}")
        all_rec[name]=(i,label)
    for q,kind,lo,hi,w in rows:
        if kind!="call":continue
        _,oper,_,_=w
        named=b"::" in raw[lo:hi].split(b"]")[0]
        selected=None if named else all_rec[oper]
        if selected:assert selected[0]<q
        rows_lean="["+",".join(f"({i},{jstr(label)})" for i,label in all_rec.values())+"]"
        item_lean="none" if named else f"(some ({selected[0]},{jstr(selected[1])}))"
        cases.append((f,raw.decode(),q,rows_lean,item_lean))
        counts["calls"]+=1
        counts["named" if named else "recursive"]+=1
        counts["written_rows"]+=len(all_rec)
        counts["aliased"]+=int(not named)
        counts["unaliased"]+=len(all_rec)-int(not named)
head="""import Yulang.GeneralDeclarativeI65I74SurfaceA2S5FieldValue603
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.LayoutArchive603
structure Fixture where
  label : String
  original : String
  call : Nat
  written : List (Nat × String)
  selected : Option (Nat × String)
"""
body="\n".join(f"def c{i} : Fixture := ⟨{jstr(f)},{jstr(raw)},{q},{ws},{item}⟩"
              for i,(f,raw,q,ws,item) in enumerate(cases))
result.write_text(head+body+"\ndef cases := ["+",".join(f"c{i}" for i in range(len(cases)))+
                  "]\nend Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.LayoutArchive603\n")
receipt.write_text(json.dumps(counts,sort_keys=True,indent=2)+"\n")
print(json.dumps(counts,sort_keys=True))

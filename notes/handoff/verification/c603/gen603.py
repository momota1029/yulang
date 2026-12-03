"""Independent role/impl and where byte-span targets from the Rust ROW/PART archive."""
import json,re,sys
from pathlib import Path
src,rows_file,output,receipt=map(Path,sys.argv[1:])
rows={}
parts={}
for ln in rows_file.read_text().splitlines():
    a=ln.split("\t")
    if a[0]=="ROW":
        _,name,pos,kind,lo,hi,rlo,rhi,w=a
        assert (lo,hi)==(rlo,rhi)
        here=(int(pos),kind,int(lo),int(hi),[bytes.fromhex(x).decode() for x in w.split(",")])
        rows.setdefault(name,[]).append(here)
    elif a[0]=="PART":
        _,name,owner,ok,olo,ohi,site,kind,parent,plo,phi,lo,hi,token=a
        parts.setdefault((name,int(owner)),[]).append((site,kind,parent,int(lo),int(hi),token))
qstr=lambda x:json.dumps(x,ensure_ascii=False)
def liststr(xs):return "["+",".join(xs)+"]"
cases=[]
stat=dict(files=0,calls=0,eligible_seats=0,where_seats=0,plain_seats=0,original_impl_bytes=0)
for name,rs in sorted(rows.items()):
    data=(src/name).read_bytes()
    assert [r[0] for r in rs]==list(range(len(rs)))
    roles={w[0]:(i,w[-2]) for i,k,a,b,w in rs if k=="role"}
    impls=[(i,a,b,w) for i,k,a,b,w in rs if k=="impl"]
    stat["files"]+=1
    for q,k,l,h,v in rs:
        if k!="call":continue
        stat["calls"]+=1
        meth=v[-1]
        wanted=[]
        for j,(i,a,b,w) in enumerate(impls):
            owner,rm=roles[w[0]]
            assert rm==w[-3]
            decl=data[a:b]
            is_list=bool(re.fullmatch(rb"impl \w+ \(list '\w+\):",decl.splitlines()[0]))
            assert is_list==(w[1]=="list")
            if not (is_list and rm==meth):continue
            stat["eligible_seats"]+=1
            stat["original_impl_bytes"]+=b-a
            wh=[e for e in parts.get((name,i),[]) if e[0]=="whereRhs"]
            clause=[e for e in parts.get((name,i),[]) if e[0]=="whereClause"]
            assert len(wh)==len(clause) and len(wh)<=1
            if not wh:
                stat["plain_seats"]+=1
                expected="none"
            else:
                stat["where_seats"]+=1
                _,kind,parent,lo,hi,tok=wh[0]
                _,_,_,cs,ce,txt=clause[0]
                assert a<=cs<lo<hi<=ce<=b
                assert data[lo:hi].decode()==tok and data[cs:ce].decode()==txt
                assert kind=="typeExpression" and parent=="typeNamedArgument"
                token=re.fullmatch(r"where '\w+: (\w+)\(out = (.*)\)",txt)
                assert token and token[2]==tok
                child=roles[token[1]][0]
                expected=f"(some ⟨{cs},{lo},{hi},{qstr(tok)},{child}⟩)"
            wanted.append(f"⟨⟨{owner},{i},{j}⟩,{a},{b},{expected}⟩")
        cases.append((name,data.decode(),q,liststr(wanted)))
header="""import Yulang.GeneralDeclarativeI65I74SurfaceA2S5WhereSource603
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Archive603
open S5
structure WhereExpected where
  clauseStart : Nat
  lo : Nat
  hi : Nat
  text : String
  roleOwner : Nat
structure SeatExpected where
  seat : Seat
  startByte : Nat
  endByte : Nat
  whereRhs : Option WhereExpected
structure Fixture where
  name : String
  text : String
  call : Nat
  seats : List SeatExpected
"""
body="\n".join(f"def c{i} : Fixture := ⟨{qstr(n)},{qstr(s)},{q},{rs}⟩" for i,(n,s,q,rs) in enumerate(cases))
output.write_text(header+body+"\ndef cases := "+liststr(f"c{i}" for i in range(len(cases)))+
                  "\nend Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Archive603\n")
receipt.write_text(json.dumps(stat,sort_keys=True,indent=2)+"\n")
print(json.dumps(stat,sort_keys=True))

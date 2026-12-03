"""Expected first head reads derived independently from Rust ROW/PART and original byte slices."""
import json,re,sys
from pathlib import Path
src,records,out,receipt=map(Path,sys.argv[1:])
files={}
children={}
for line in records.read_text().splitlines():
    p=line.split("\t")
    if p[0]=="ROW":
        _,f,i,k,lo,hi,rlo,rhi,words=p
        assert (lo,hi)==(rlo,rhi)
        files.setdefault(f,[]).append((int(i),k,int(lo),int(hi),[bytes.fromhex(x).decode() for x in words.split(",")]))
    elif p[0]=="PART":
        _,f,i,_,_,_,site,kind,parent,_,_,lo,hi,txt=p
        children.setdefault((f,int(i)),[]).append((site,kind,parent,int(lo),int(hi),txt))
def key(i):return i+16
def lab(name):
    n=0
    for b in name.encode("utf-8"):
        n=257*n+b+1
    return n
def ident(v):return json.dumps(v,ensure_ascii=False)
def lstr(xs):return "["+",".join(xs)+"]"
cases=[]
info=dict(files=len(files),calls=0,unavailable_root=0,no_where=0,no_child_head=0,
          inspected_named=0,inspected_record=0,candidate_attempts=0,matches=0,mismatches=0)
for f,rs in sorted(files.items()):
    buf=(src/f).read_bytes()
    assert [r[0] for r in rs]==list(range(len(rs)))
    roles={w[0]:(i,w[-2]) for i,k,_,_,w in rs if k=="role"}
    enums={(w[0],w[1]):i for i,k,_,_,w in rs if k=="enum"}
    enum_id={n:i for (n,t),i in enums.items()}
    loop={w[0]:(i,w[3]) for i,k,_,_,w in rs if k=="recursive"}
    impls=[]
    for i,k,a,b,w in rs:
        if k!="impl":continue
        line=buf[a:b].splitlines()[0]
        m=re.fullmatch(rb"impl (\w+) (\(list '\w+\)|\w+):",line)
        assert m and m[1].decode()==w[0]
        list_head=m[2].startswith(b"(list ")
        assert list_head==(w[1]=="list")
        assert roles[w[0]][1]==w[-3]
        impls.append((i,len(impls),w[0],w[-3],None if list_head else m[2].decode()))
    for q,k,lo,hi,call in rs:
        if k!="call":continue
        info["calls"]+=1
        _,op,arg,method=call
        roots=[r for r in impls if r[3]==method and r[4] is None]
        if len(roots)!=1:
            info["unavailable_root"]+=1
            trace=".noUniqueRoot"
        else:
            i,rank,rrole,_,_=roots[0]
            r=f"⟨{roles[rrole][0]},{i},{rank}⟩"
            raw=children.get((f,i),[])
            cls=[a for a in raw if a[0]=="whereClause"]
            if not cls:
                info["no_where"]+=1
                trace=f"(.noWrittenWhere {r})"
            else:
                assert len(cls)==1
                _,kind,_,start,end,cl=cls[0]
                m=re.fullmatch(r"where '\w+: (\w+)\(out = (.*)\)",cl)
                assert m and buf[start:end].decode()==cl
                child=m[1]
                rhs=[a for a in raw if a[0]=="whereRhs"]
                assert len(rhs)==1
                _,kind,parent,at,stop,tok=rhs[0]
                assert tok==m[2] and buf[at:stop].decode()==tok and parent=="typeNamedArgument"
                slot=4*q+3
                d=f"⟨{q},{r},{key(roles[child][0])},{key(i)},{slot},{start},{at}⟩"
                probes=[r for r in impls if r[2]==child]
                if not probes:
                    info["no_child_head"]+=1
                    trace=f"(.noChildHead {d})"
                else:
                    if b"::" in buf[lo:hi].split(b"]")[0]:
                        owner=enums[(op,arg)]
                        outer=f"(.named {owner} {key(owner)} {slot})"
                        actual=op
                        info["inspected_named"]+=1
                    else:
                        j,label=loop[op]
                        assert j<q
                        outer=f"(.recordRoot {j} {lab(label)} 2 {slot})"
                        actual=None
                        info["inspected_record"]+=1
                    marks=[]
                    for ix,ordinal,_,_,h in probes:
                        good=h is not None and h==actual
                        expected=".genericList" if h is None else f"(.rigid {key(enum_id[h])})"
                        marks.append(f"⟨{ix},{ordinal},{expected},{'true' if good else 'false'}⟩")
                        info["candidate_attempts"]+=1
                        info["matches" if good else "mismatches"]+=1
                    trace=f"(.inspected {d} {outer} {lstr(marks)})"
        cases.append((f,buf.decode(),q,trace))
head="""import Yulang.GeneralDeclarativeI65I74SurfaceA2S5InspectGoal604
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Archive604
structure Fixture where
  sourceName : String
  original : String
  call : Nat
  expected : Trace
"""
body="\n".join(f"def case{i} : Fixture := ⟨{ident(f)},{ident(s)},{q},{tr}⟩"
               for i,(f,s,q,tr) in enumerate(cases))
out.write_text(head+body+"\ndef cases := ["+",".join(f"case{i}" for i in range(len(cases)))+
               "]\nend Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Archive604\n")
receipt.write_text(json.dumps(info,indent=2,sort_keys=True)+"\n")
print(json.dumps(info,sort_keys=True))

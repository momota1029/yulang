"""Record actual comparison boundaries. Count suffix lengths, not lookups after short circuit."""
from pathlib import Path
import csv
import sys
from compare import save


def parse(folder):
    choices=[]
    steps=[]
    for name in ("focus","extra","rename"):
        with (folder/f"verify.{name}.events").open() as f:
            for line in f:
                tag,*a=line.split()
                if tag=="case":
                    case=int(a[-1])
                    info=dict(series=name,case=case,record_keys=0,record_origins=0,
                              full_keys=0,full_origins=0,delta_keys=0,delta_origins=0,
                              cuts=0,matched=0,hits=0,captured=0)
                    suffix=None
                elif tag=="suffix":
                    assert suffix is None
                    suffix=tuple(map(int,a))
                elif tag=="cut":
                    step,at,n,k,o,prior,mask=map(int,a)
                    fk,fo,ek,eo=suffix
                    suffix=None
                    assert info["cuts"]==step
                    row=dict(series=name,case=case,step=step,at=at,n=n,prior=prior,
                             keys=k,origins=o,from_keys=fk,from_origins=fo,
                             old_keys=ek,old_origins=eo,mask=mask)
                    steps.append(row)
                    info["full_keys"]+=k
                    info["full_origins"]+=o
                    if prior:
                        info["delta_keys"]+=ek-fk if ek==k else 0
                        info["delta_origins"]+=eo-fo if eo==o else 0
                    info["cuts"]+=1
                    info["matched"]+=mask==31
                elif tag=="sealed":
                    n,k,o=map(int,a)
                    assert n==info["cuts"]
                    info["record_keys"]=k
                    info["record_origins"]=o
                elif tag=="discard":
                    raise RuntimeError((name,case,"record discarded"))
                elif tag=="guard" and a[0]=="0":
                    info["hits"]+=1
                    info["captured"]+=int(a[1])
                elif tag=="done":
                    assert suffix is None
                    choices.append(info)
    save(folder/"cases.csv",choices)
    save(folder/"cuts.csv",steps)


def check(folder):
    def read(name):
        with (folder/name).open() as f:
            return [{k:(v if k=="series" else int(v)) for k,v in row.items()} for row in csv.DictReader(f)]
    cases=read("cases.csv")
    cuts=read("cuts.csv")
    assert len(cases)==6+4+3
    assert sum(c["cuts"] for c in cases)==len(cuts)
    for c in cases:
        rows=[r for r in cuts if (c["series"],c["case"])==(r["series"],r["case"])]
        assert [r["step"] for r in rows]==list(range(c["cuts"]))
        assert c["matched"]==sum(r["mask"]==31 for r in rows)
        assert all(not r["prior"] or r["mask"]==31 for r in rows[:-1])
        for key in ("keys","origins"):
            assert c["full_"+key]==sum(r[key] for r in rows)
            assert c["delta_"+key]==sum(r[key]-r["from_"+key] for r in rows
                if r["prior"] and r[key]==r["old_"+key])
            if rows and not rows[0]["prior"]:
                assert c["record_"+key]==rows[-1][key]
            for i,r in enumerate(rows):
                assert r["from_"+key] in (0, rows[i-1][key] if i else 0)
    assert [r["captured"] for r in cases[:6]] == [0,291,0,291,291,110]


if __name__=="__main__":
    folder=Path(sys.argv[1])
    if (folder/"verify.focus.events").exists():
        parse(folder)
    check(folder)

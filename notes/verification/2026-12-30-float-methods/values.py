"""Compare binary64 outputs to R. No decimal approximation of R values is involved."""
import csv
import math
import os
from pathlib import Path
import struct
import subprocess
import sys
from collections import defaultdict

def bits(x):
    return int.from_bytes(struct.pack(">d",x),"big")

def ordinal(x):
    # Adjacent floats are one step apart. Map the two zeros to one position.
    sign=1<<63
    n=bits(x)
    return sign-n if n>=sign else n

def arg(s):
    if not s:
        return "0x0p+0"
    if s.endswith("/0.0"):
        return {"0.0":"NaN","1.0":"Inf","-1.0":"-Inf"}[s.split("/")[0]]
    return float(s).hex()

def compare(d, old, current):
    env=dict(os.environ,YUAMI_CACHE="off",YULANG_CACHE="off",OPENBLAS_NUM_THREADS="1")
    recs=[]
    for key in ("unary","binary","stats","local","tails"):
        data=list(csv.reader((d/(key+".csv")).open()))
        outputs=[]
        for version,exe in [("after",current),("before",old)]:
            if version=="before" and key in ("unary","binary"):
                continue
            text=subprocess.check_output([exe,d/(key+".yu")],env=env,text=True,timeout=90)
            values=list(map(float,text.splitlines()))
            assert len(values)==len(data)
            outputs.append((version,values))
        for i,(f,x,y) in enumerate(data):
            label=("methods" if key in ("unary","binary") else "stats")
            for version,values in outputs:
                recs.append((label,version,f,arg(x),arg(y),values[i]))
    path=d/"values.tsv"
    path.write_text("".join(f"{f}\t{x}\t{y}\n" for _,_,f,x,y,_ in recs))
    out=subprocess.check_output(["Rscript","--vanilla",Path(__file__).with_name("values.R"),path],env=env,text=True)
    refs=[float.fromhex(s) for s in out.splitlines()]
    assert len(refs)==len(recs)
    by=defaultdict(list)
    for (label,version,f,x,y,v),r in zip(recs,refs):
        by[label,version,f].append((v,r))
        if v==r==0 and bits(v)!=bits(r):
            print(label,version,f,x,y,v,r,file=sys.stderr)
        if not ((math.isnan(v) and math.isnan(r)) or v==r or (math.isfinite(v) and math.isfinite(r))):
            print(label,version,f,x,y,v,r,file=sys.stderr)
    writer=csv.writer(sys.stdout,lineterminator="\n")
    writer.writerow(["group","version","name","n","finite_pairs","max_abs","max_steps","zero_sign","special_different"])
    for group,items in sorted(by.items()):
        pairs=[(v,r) for v,r in items if math.isfinite(v) and math.isfinite(r)]
        steps=[abs(ordinal(v)-ordinal(r)) for v,r in pairs]
        zeros=sum(1 for v,r in pairs if v==r==0 and bits(v)!=bits(r))
        nonfinite=sum(1 for v,r in items if not (math.isfinite(v) and math.isfinite(r)) and
                      not ((math.isnan(v) and math.isnan(r)) or v==r))
        writer.writerow([*group,len(items),len(pairs),max(abs(v-r) for v,r in pairs),max(steps),zeros,nonfinite])

if __name__=="__main__":
    compare(*[Path(a).absolute() for a in sys.argv[1:]])

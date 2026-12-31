"""Report the ELF functions covering changed bytes, when .text lengths match."""
from bisect import bisect_right
from collections import Counter
from subprocess import check_output
import sys

def text_section(path):
    sections = check_output(["readelf", "-SW", path], text=True).splitlines()
    [text] = [s.split() for s in sections if " .text " in s]
    ip, offset, size = (int(x,16) for x in text[3:6])
    with open(path, "rb") as f:
        f.seek(offset)
        data = f.read(size)
    assert len(data)==size
    return ip, data

base, left = text_section(sys.argv[1])
symbols = check_output(["nm", "-nSC", sys.argv[1]], text=True).splitlines()
rows = [s.split(maxsplit=3) for s in symbols]
functions = sorted((int(x,16),int(n,16),label) for x,n,t,label in (r for r in rows if len(r)==4)
                   if t in ("T","t") and base <= int(x,16)<base+len(left))
starts = [x for x,_,_ in functions]
for variant in sys.argv[2:]:
    entry, right = text_section(variant)
    assert len(left)==len(right)
    diffs = Counter()
    for i in range(0,len(left),4096):
        x,y = left[i:i+4096],right[i:i+4096]
        if x==y:
            continue
        for j,(a,b) in enumerate(zip(x,y)):
            if a!=b:
                addr = base+i+j
                fn,size,label = functions[bisect_right(starts,addr)-1]
                diffs[label if fn<=addr<fn+size else "<unknown>"]+=1
    print(variant.split("/")[-1],entry-base,len(left),sum(diffs.values()),len(diffs),sep="\t")
    for label,n in diffs.most_common(20):
        print("function",n,label,sep="\t")

"""Group nested calls of the article's typesetter by source location."""
from pathlib import Path
import re,sys
from collections import defaultdict
src = Path("lib/std/yumark/typeset.yu").read_bytes()
lines = src.splitlines()
table = defaultdict(lambda: [0,0,0])
for row in Path(sys.argv[1]).read_text().splitlines():
    if not row.startswith("body_work "):
        continue
    _,n,a,b,ns,own,steps,nested,sample=row.split()
    a,b = int(a),int(b)
    if int(n) or b>len(src) or not src[a:b].startswith(bytes.fromhex(sample)):
        continue
    line=src.count(b"\n",0,a)+1
    k=line
    while k>1 and not re.match(rb"(pub |my |our )?\w+", lines[k-1]):
        k-=1
    name=lines[k-1].decode().split("=")[0].split("(")[0].strip()
    v=table[(line,name)]
    v[0]+=1
    v[1]+=int(steps)
    v[2]+=int(steps)-int(nested)
print("line\tcalls\tsteps_including_children\tsteps_here\tdefinition")
for (line,name),(n,count,local) in sorted(table.items(), key=lambda x:-x[1][1])[:30]:
    print(line,n,count,local,name,sep="\t")

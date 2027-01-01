from collections import Counter
import sys
slots={}
weights=Counter()

def show():
    for (a,b),n in weights.most_common(20):
        print(n,a,b)
    weights.clear()
    slots.clear()

for line in sys.stdin:
    if line.startswith("range "):
        _,start,n,site,shape=line.split(maxsplit=4)
        slots[int(start)] = (site,shape.strip(),int(n))
    elif line.startswith("edge "):
        _,pc,base,n,unique,kind,gap,*_=line.split()
        if kind=="feeds" and gap=="0":
            weights[slots.get(int(base)),slots.get(int(base)+int(n))]+=int(n)
    else:
        show()
        print(line.strip())
show()

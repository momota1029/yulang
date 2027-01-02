"""Distribution of directed product comparisons at each expansion, including empty layouts."""
from collections import Counter
import csv
import sys

counts=Counter()
for file in sys.argv[1:]:
    label = file.split('/')[-1]
    stack=[]
    for line in open(file):
        op,*d=line.split()
        if op=='CASE' and d[0]!='0':
            break
        if op=='IN':
            stack.append((d[0],[]))
        elif op=='OUT':
            k,edges=stack.pop()
            if k=='expand':
                counts[label,len(edges),len(set(edges))]+=1
        elif op=='WIDTH':
            assert stack[-1][0]=='expand'
            stack[-1][1].append(int(d[0]))
    assert not stack
out=csv.writer(sys.stdout,lineterminator='\n')
out.writerow(['phase','comparisons','sources','expansions'])
out.writerows([*k,v] for k,v in sorted(counts.items()))

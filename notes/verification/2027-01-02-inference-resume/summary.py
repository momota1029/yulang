"""Recompute counts per pass. A cut is one occurrence of solve_cut_from."""
from collections import Counter,defaultdict
from pathlib import Path
import csv
import sys

root = Path(sys.argv[1])
def read(name):
    with (root/(name+'.csv')).open() as f:
        return [{k: int(v) if v.isdigit() else v for k,v in row.items()} for row in csv.DictReader(f)]


for phase in ('initial','warm'):
    print(phase)
    links = [r for r in read('links') if r['phase']==phase]
    for side in ('all','p','q'):
        group = [r for r in links if side=='all' or r['side']==side]
        structured = [r for r in group if r['left']!='leaf']
        def cuts(rows):
            return len({(r['case'],r['cut']) for r in rows})
        print(side, 'cuts', cuts(group), 'links',len(group),'structured sources',len(structured))
        print('pair of heads',Counter((r['left'],r['right']) for r in structured))
        print('same, present, added, bound',Counter((r['same'],r['present'],r['added'],r['bound']) for r in structured))
    if (root/'models.csv').exists():
        models=[r for r in read('models') if r['phase']==phase]
        print('all models',len(models),'success',sum(r['accepted'] for r in models))
        for why in ('all','from','to','none'):
            candidates=[r for r in models if r['defaults'] and (why=='all' or r['why']==why)]
            print(why,len(candidates), {k:sum(r[k] for r in candidates) for k in
                 ('ports','edges','elements','defaults','inspected','queries','accepted')})
        print('early by case', Counter(r['case'] for r in models if r['why']!='none').most_common(8))
        head = [r for r in models if r["why"]=="from" and r["inspected"]==1]
        print("first only",len(head),"ports",sum(r["ports"] for r in head))
    if (root/'replay.csv').exists():
        replay=[r for r in read('replay') if r['phase']==phase]
        print('replays',len(replay),'ports',sum(r['ports'] for r in replay),'targets',Counter(r['targets'] for r in replay).most_common(8))
        print('one, <=4 sources',sum(r['targets']==1 and r['largest']<=4 for r in replay))

"""Keep the structured endpoint observations and each preflight outcome."""
import csv
from pathlib import Path
import sys

p, d, out = map(Path, sys.argv[1:])
out.mkdir(exist_ok=True)
where = {}
sizes = {}
checked = set()
phases = ['initial','warm']
for phase in phases:
    with (d/phase/'pairs.csv').open() as f:
        for r in csv.DictReader(f):
            for s,key in [('p','first'),('q','second')]:
                place = phase, r['case'], int(r[key])
                assert place not in where
                where[place] = s if r[s+'_cut_cases']=='1' else '-'
                sizes[place] = int(r['decision' if s == 'p' else 'ordinary'])

phase = None
stack = []
links, builds, replays = [], [], []
for line in p.open():
    op,*a=line.split()
    if op == 'PASS':
        phase = phases[0] if phase is None else phases[1]
    elif op == 'CASE':
        assert not stack
        case = a[1]
        index = 0
    elif op == 'IN':
        stack.append(a[0])
        if a[0]=='solve':
            frame = index
            place = phase,case,index
            side = where.get(place,'-')
            if place in sizes:
                assert sizes[place]==int(a[1]),place
                checked.add(place)
            cut = None
        elif a[0]=='cut':
            cut = dict(id=index,links=[],blocked=False)
        elif a[0]=='model':
            model = None
        index += 1
    elif op == 'OUT':
        tag = stack.pop()
        if tag=='continuation' and cut:
            if cut['blocked']:
                for row in cut['links']:
                    assert 'added' in row
                    links.append(row)
            cut=None
    elif op == 'OBSERVE':
        assert 'cut' in stack
        cut['n'] = int(a[2])
    elif op == 'LINK':
        f,t,x,y,i,j,has=a
        cut['links'].append(dict(phase=phase,case=case,solve=frame,side=side,cut=cut['id'],
                                 source=f,target=t,left=x,right=y,same=int(i==j),present=has))
    elif op=='GATE' and a[0]=='leaves.source':
        cut['blocked']=True
    elif op=='CONT':
        cursor = 0
        previous = 0
        if cut and cut['blocked']:
            assert len(cut['links'])==int(a[0])
    elif op=='ADD' and cut and cut['blocked']:
        row=cut['links'][cursor]
        assert (row['source'],row['target'])==tuple(a[:2])
        row.update(added=int(a[2])-previous,bound=int(a[4]))
        previous=int(a[2])
        cursor+=1
    elif op=='BUILD':
        assert stack[-1]=='model'
        why,ports,edges,elements,defaults,inspected=a
        model=dict(phase=phase,case=case,entry=index-1,why=why,ports=ports,edges=edges,
                   elements=elements,defaults=defaults,inspected=inspected,queries=0,accepted=0)
        builds.append(model)
    elif op=='QUERIES':
        model['queries']=1
    elif op=='ACCEPT':
        assert model['queries'] and model['why']=='none'
        model['accepted']=1
    elif op=='REPLAY':
        ports,initial,defaults,targets,largest,subset=a
        replays.append(dict(phase=phase,case=case,ports=ports,initial=initial,defaults=defaults,
                            targets=targets,largest=largest,subset=subset))

assert not stack and phase=='warm' and checked == set(sizes)
for name,values in [('links',links),('models',builds),('replay',replays)]:
    if values:
        with (out/(name+'.csv')).open('w') as f:
            w=csv.DictWriter(f, fieldnames=list(values[0]),lineterminator='\n')
            w.writeheader()
            w.writerows(values)
        print(name,len(values))

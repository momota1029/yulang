"""Check edge lifetimes and prefix predictions on the first solve of each body."""
from collections import Counter
from pathlib import Path
import csv
import sys

import resume
from read import cases
from propagate import checked, summary, propagate, down

cuts = ('start','e1','e4','e16','e64','e256','body','solve','align')
counts = 'component start flow foreign body solve align upper same_branch probe active origin_switch stopped_edges sent empty pops scalar_pops pop_duplicates queue_equal identical body_pending solve_pending align_pending before visits writes distinct_visited unvisited'.split()
fields = 'sampled known_ports pending before plain eventual confirmed discarded read read_before changed_reads early_sources plain_reads known_demand known_writes'.split()
fields += 'aborted wasted attempted proof_edges cold raw seed edge reused reused_active remaining saved no_work'.split()
bounds = [b+'_'+k for b in ('hi','lo')
          for k in ('changed','matched','witnessed','predicted','absent','incompatible','unsupported')]


def analyze(c, totals, stages, workload, active, index):
    totals['component'] += 1
    images = c.images
    for tag in ('start','body','solve','align','upper'):
        totals[tag] += int(tag in images)
    if 'start' not in images:
        assert not c.flow and 'solve' not in images
        return
    start = images['start']
    shipped = start.pending + [(a,b) for _,a,b in c.flow]
    for a,b in shipped:
        workload.write(f'{a} {b}\n')
    workload.write('\n')
    totals['sent'] += len(shipped)
    totals['flow'] += len(c.flow)
    totals['empty'] += int(not shipped)
    totals['foreign'] += c.foreign
    totals['origin_switch'] += int(any(branch != start.branch for branch,_,_ in c.flow))
    for name in ('body','solve','align'):
        if name in images:
            totals[name+'_pending'] += len(images[name].pending)
    if 'upper' not in images:
        for tag in cuts:
            if tag in images:
                img = images[tag]
                wasted = []
                propagate(img.upper,img.candidates(),trace=wasted)
                stages[tag].update(aborted=1,wasted=len(wasted))
    if 'solve' not in images:
        totals['stopped_edges'] += len(shipped)
        return
    s = images['solve']
    if 'body' in images:
        totals['queue_equal'] += int(images['body'].pending == s.pending)
    if 'align' in images:
        a = images['align']
        totals['identical'] += int(start.branch == s.branch == a.branch
                                    and shipped == s.pending == a.pending)
    totals['pops'] += len(c.pops)
    totals['scalar_pops'] += sum(x[2] for x in c.pops)
    totals['pop_duplicates'] += len(c.pops) - len(set(c.pops))
    if 'upper' not in images:
        return
    u, result, replayed = checked(c)
    assert all(img.family == start.family for img in images.values())
    if c.visits:
        totals['active'] += 1
        pos = {v:i for i,v in enumerate(u.upper)}
        values = [128 if x == -1 else x for state in (u.upper,result) for x in state.values()]
        print(index, len(pos), len(c.visits), *values,
              *(pos[v] for edge in u.before for v in edge), file=active)
    totals['same_branch'] += int(u.branch == start.branch)
    totals['probe'] += u.probe
    totals['before'] += len(u.before)
    totals['visits'] += len(c.visits)
    totals['writes'] += sum(w for _,_,w in c.visits)
    visited = {(a,b) for a,b,_ in c.visits}
    goal = set(u.before)
    assert visited <= goal
    totals['distinct_visited'] += len(visited)
    totals['unvisited'] += len(goal-visited)
    lower = propagate(u.lower,u.before,False)
    for name in cuts:
        if name not in images:
            continue
        img = images[name]
        st = stages[name]
        edges = img.candidates()
        raw = set(img.before) | set(img.pending)
        plain = set(edges)
        verified = [e for e in edges if e in goal]
        st.update(sampled=1,known_ports=len(img.lower),pending=len(img.pending),before=len(img.before),
                  plain=len(edges),eventual=len(goal),confirmed=len(verified),discarded=len(plain-goal),
                  read=len(c.visits),read_before=sum((a,b) in raw for a,b,_ in c.visits),
                  changed_reads=sum(w for a,b,w in c.visits if (a,b) in raw),
                  early_sources=sum((a,b) in plain and img.upper[b] != -1 for a,b,_ in c.visits))
        st.update(resume.run(img, edges, u, goal, result, len(c.visits)))
        for key, final, reverse in [('hi', result, True), ('lo', lower, False)]:
            audited, values = summary(img,edges,u,final,verified,reverse)
            if reverse:
                for a,b,changed,demand in replayed:
                    if (a,b) in plain:
                        st['plain_reads'] += 1
                        if down(audited[b]) == demand:
                            st['known_demand'] += 1
                            st['known_writes'] += changed
            st.update({key+'_'+k:v for k,v in values.items()})


def writer(f, header):
    w = csv.writer(f, lineterminator='\n')
    w.writerow(header)
    return w


def run(tape, out):
    with ((out/'counts.csv').open('w') as cf, (out/'prefix.csv').open('w') as pf,
          (out/'cold.jobs').open('w') as cold_jobs, (out/'warm.jobs').open('w') as warm_jobs,
          (out/'cold').open('w') as cold, (out/'warm').open('w') as warm):
        cw = writer(cf, ['pass','case',*counts])
        pw = writer(pf, ['pass','case','cut',*fields,*bounds])
        order = []
        for key, components in cases(tape):
            order.append(key)
            totals = Counter()
            stages = {k:Counter() for k in cuts}
            for component in components:
                workload, active = (cold,cold_jobs) if key[0]==1 else (warm,warm_jobs)
                analyze(component,totals,stages,workload,active,key[1])
            cw.writerow([*key,*(totals[k] for k in counts)])
            for name,st in stages.items():
                pw.writerow([*key,name,*(st[k] for k in fields+bounds)])
        assert order == [(p,i) for p in (1,2) for i in range(43)]


if __name__ == '__main__':
    run(sys.argv[1],Path(sys.argv[2]))

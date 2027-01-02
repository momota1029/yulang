"""Match solves structurally, then join to separate thread-clock passes by the checked entry sequence."""
import csv
from collections import Counter, defaultdict
from pathlib import Path
import sys

out = Path(sys.argv[1])
out.mkdir(exist_ok=True)
cases, costs, series, pairs = {}, [], [], []
resources = defaultdict(Counter)
stages = "copy snapshot literals model cut continuation inner align expand values inputs".split()


def save(name, rows):
    with (out / (name + ".csv")).open("w") as f:
        table = csv.DictWriter(f, fieldnames=list(rows[0]), lineterminator="\n")
        table.writeheader()
        table.writerows(rows)


def ints(s):
    return list(map(int, s[1:].split(','))) if s != '/' else []


def changes(initial, final, n):
    if not initial or not final:
        return dict(merges=-1, splits=-1)
    a, b = initial[-1][:n], final[-1][:n]
    if len(a) != n or len(b) != n:
        return dict(merges=-1, splits=-1)
    intersections = len(set(zip(a, b)))
    return dict(merges=intersections-len(set(b)), splits=intersections-len(set(a)))


def common(a, b):
    n = 0
    for x, y in zip(a, b):
        if x != y:
            break
        n += 1
    return n


def describe(prev, cur):
    i, j = prev['i'], cur['i']
    w = prev['wave']
    inside = prev['frame'] is cur['frame']
    choices = {kind for kind, result, source in w['picks']}
    classified = {result for kind, result, source in w['picks']}
    dots = w['items']
    n = w['base']
    extra = cur['edges'][len(prev['edges']):]
    row = dict(case=case, first=i, second=j, same_frame=int(inside),
               final=int(cur['last'] and inside), direct=int(w is cur['latest'] and inside),
               dots=len(dots), picked=len(classified), kind='+'.join(sorted(choices)) or '-',
               known=sum(d[4] for d in dots), owner=sum(d[5] for d in dots),
               indexed=sum(d[2] for d in dots), numeric=sum(d[-1]=='#' for d in dots),
               writes=sum(d[3] for d in dots), names='+'.join(d[-1] for d in dots),
               answer=w.get('answer', '-'), base=n, decision=prev['size'], ordinary=cur['size'],
               old_edges=len(prev['edges']), appended=len(extra),
               old_old=sum(max(a,b)<n for a,b in extra),
               crossing=sum(min(a,b)<n<=max(a,b) for a,b in extra))
    row.update(prev['flags'])
    row.update(changes(prev['colors'],cur['colors'],n))
    first = changes(prev['colors'][:1], cur['colors'][:1], n)
    row.update({'first_' + k: v for k, v in first.items()})
    for p, record in [('p',prev), ('q',cur)]:
        row[p+'_expansions'] = len(record['colors'])
        row[p+'_width'] = record['width']
        row[p+'_derived'] = record['derived']
        for phase in ['cut', 'continuation']:
            row[p+'_'+phase] = len(record[phase])
            row[p+'_'+phase+'_align'] = record['align'][phase]
        row[p+'_other_align'] = record['align']['other']
        x, y = (record['links'][k] for k in ('cut', 'continuation'))
        row[p+'_cut_prefix'] = sum(common(a, b) for a, b in zip(x, y))
        row[p+'_cut_cases'] = int(bool(x and y))
        row[p+'_cut_same'] = int(bool(x and y and x == y))
        row[p+'_cut_nonempty'] = int(bool(x and y and x == y and any(x)))
        left, right = (record['models'][k] for k in ('cut', 'continuation'))
        row[p+'_cut_labels'] = int(bool(left and left == right))
        row[p+'_cut_sizes'] = int(bool(left and left == right and record['pending']['cut'] == record['pending']['continuation']))
    for phase in ['cut', 'continuation', 'other']:
        # Only a positional comparison: same IDs need not denote the same layouts.
        a, b = (r['links'][phase] for r in (prev, cur))
        row[phase+'_links'] = sum(len(x) for x in a)
        row[phase+'_shared'] = sum(common(x, y) for x,y in zip(a,b))
    return row


flags = 'defaults calls indexed_writes elements operators comparisons products shared top casts spreads pending_reads'.split()
for line in open(sys.argv[2]):
    op, *d = line.split()
    if op == 'CASE':
        run, case = int(d[0]), d[1]
        stack, frames, active, last = [], [], [], {}
        wave = None
        seq, rows = [], []
        if run == 0:
            assert case not in cases
            cases[case] = (seq,rows)
        else:
            expected, rows = cases[case]
            ns = []
    elif op == 'IN':
        parent = stack[-1] if stack else -1
        stack.append(len(seq))
        seq.append((d[0],int(d[1]),parent))
        if active:
            phase = next((seq[i][0] for i in reversed(stack)
                          if seq[i][0] in ('cut', 'continuation')), 'other')
            record = active[-1]
            if d[0] in ('cut', 'continuation'):
                assert not any(seq[i][0] in ('cut', 'continuation') for i in stack[:-1])
                record[phase].append(stack[-1])
            if d[0] == 'align':
                record['align'][phase] += 1
            if d[0] == 'expand':
                record['links'][phase].append([])
                record['current'] = record['links'][phase][-1]
                record['phase'] = phase
        if d[0]=='frame':
            frames.append(dict(latest=None,final=False,inputs=None))
    elif op == 'OUT':
        tag = seq[stack.pop()][0]
        if tag == 'frame':
            frames.pop()
        elif tag == 'solve':
            active.pop()
    elif op == 'WAVE':
        family, base, count, positions, reads, infix = map(int,d)
        assert wave is None
        wave=dict(base=base, count=count, family=family, only=count and not (positions or reads or infix),
                  items=[], picks=[], copy=len(seq))
        frames[-1]['latest'] = wave
    elif op == 'DOT':
        wave['items'].append((*map(int,d[:6]),d[6]))
    elif op == 'ANSWER':
        wave['answer'] = d[0]
        wave = None
    elif op == 'LAST':
        frames[-1]['final'] = d[1]=='0'
    elif op == 'PICK':
        frames[-1]['latest']['picks'].append((d[0],int(d[1]),int(d[2])))
    elif op == 'TRY':
        frames[-1]['inputs'] = tuple(map(int,d))
    elif op == 'INDEXED':
        index = frames[-1]['inputs']
        if index:
            resources[case]['built'] += 1
            resources[case]['ports'] += seq[-1][1]
            if index[1] or (index[0]==1 and index[2]):
                resources[case]['early_candidate'] += 1
                resources[case]['candidate_ports'] += seq[-1][1]
        frames[-1]['inputs'] = None
    elif op == 'SOLVE':
        family, probe, decision = map(int,d[:3])
        edges = [tuple(map(int,e.split(':'))) for e in d[-1][1:].split(',')] if d[-1]!='/' else []
        assert len(edges)==int(d[-2])
        i = stack[-1]
        assert seq[i][0]=='solve' and len(flags)==len(d)-5
        frame = frames[-1] if frames else None
        current=dict(i=i, size=seq[i][1], family=family, edges=edges,
                     flags=dict(zip(flags,map(int,d[3:-2]))), colors=[],width=0,derived=0,
                     models=defaultdict(list), pending=defaultdict(list),
                     cut=[], continuation=[], align=Counter(), links=defaultdict(list),
                     frame=frame, last=bool(frame and frame['final']),
                     latest=frame['latest'] if frame else None, wave=wave if decision else None)
        assert not active, "overlapping solve_from spans"
        active.append(current)
        prev=last.get(family)
        if not probe and not decision and prev and prev['wave'] and prev['wave']['only']:
            old = prev['edges']
            if len(edges)>len(old) and edges[:len(old)]==old and prev['size']!=current['size']:
                assert prev['wave']['family']==family
                rows.append((prev,current))
        last[family] = current
    elif op == 'COLORS' and active and active[-1]['family']==int(d[0]):
        labels = ints(d[2])
        assert all(labels[i] == i for i in labels)
        assert seq[stack[-1]][0] == 'expand'
        record = active[-1]
        record['colors'].append(labels)
        record['models'][record['phase']].append(labels)
        record['pending'][record['phase']].append(int(d[1]))
    elif op == 'WIDTH' and active:
        active[-1]['current'].append(tuple(map(int, d)))
        active[-1]['width']+=1
        active[-1]['derived']+=int(d[2])
    elif op == 'NS':
        idx=len(ns)
        assert expected[idx][:2]==(d[0],int(d[1])), (case,run,idx,expected[idx],d)
        ns.append(int(d[2]))
    elif op == 'DONE':
        assert not stack and not frames and not active and wave is None
        if run==0:
            for a,b in rows:
                a['row']=describe(a,b)
                pairs.append(a['row'])
            continue
        assert len(ns)==len(expected), (case,run,len(ns),len(expected))
        which={}
        for a,b in rows:
            assert expected[a['wave']['copy']][0]=='copy'
            for i,tag in [(a['wave']['copy'],'copy'),(a['i'],'p'),(b['i'],'q')]:
                assert i not in which
                which[i]=(tag,a['i'])
        scope, budget = [], Counter()
        exclusive=ns.copy()
        for i,(tag,n,parent) in enumerate(expected):
            outer=scope[parent] if parent>=0 else None
            assert not (outer and i in which)
            scope.append(which.get(i,outer))
            if parent>=0:
                exclusive[parent]-=ns[i]
            if tag=='solve':
                budget['all_solve']+=ns[i]
            if tag=='frame':
                budget['frames']+=1
            if tag=='inputs':
                budget['inputs']+=ns[i]
        pair_cost = defaultdict(Counter)
        for i,(tag,n,_) in enumerate(expected):
            assert exclusive[i]>=0
            if scope[i]:
                role,first=scope[i]
                part=tag if tag in stages else 'other'
                budget[role]+=exclusive[i]
                if role!='copy':
                    budget[role+'_'+part]+=exclusive[i]
                pair_cost[first][role]+=exclusive[i]
        for a,b in rows:
            entry = dict(case=case, first=a['i'], run=run, **pair_cost[a['i']])
            for p, record in [('p',a), ('q',b)]:
                for k in ('cut', 'continuation'):
                    entry[p+'_'+k] = sum(ns[i] for i in record[k])
                assert entry[p+'_cut'] + entry[p+'_continuation'] <= entry[p]
            series.append(entry)
        cols=['all_solve','frames','inputs','copy','p','q']+[s+'_'+t for s in ['p','q'] for t in stages+['other']]
        costs.append(dict(case=case,run=run,check=int(d[0]),**{k:budget[k] for k in cols}))

assert len(cases)==43 and len(costs) in (86,172)
save('pairs',pairs)
save('costs',costs)
save('series',series)
save('inputs',[dict(case=k,**{x:v[x] for x in ['built','ports','early_candidate','candidate_ports']}) for k,v in resources.items()])

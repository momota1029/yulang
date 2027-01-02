"""Match every original job before carrying over its three old timing samples."""
from collections import Counter
import csv
from pathlib import Path
from statistics import median
import sys

prior = Path(__file__).resolve().parent.parent / '2027-01-02-inference-ready'
sys.path.insert(0, str(prior))
from extract import rows, save

FIELDS = ('cells active_cells casts requests chosen local local_count cps '
          'stored capture saved weak owners roots rows shapes leaves tails '
          'limits repeated demanded heads centers constrained').split()
WRITES = 'numeric plans arguments other'.split()
OTHER = ('construction_casts result_members local_groups field_checks reference_checks '
         'enum_lists top_lists top_cells binding_arrows float_cells column_plans '
         'buffered_plans method_plans fixed_roles display_plans keyed_plans operand_plans '
         'callback_inputs receiver_plans reference_keys numbers lambdas').split()
BLOCKERS = 'cells casts requests local cps stored capture saved weak'.split()


def extract(folder):
    reduced = folder/'reduced'
    events = []
    active = False
    with (folder/'events').open() as source, reduced.open('w') as rest:
        for line in source:
            key,*args = line.split()
            if key == 'detail':
                assert active
                events[-1][0] = list(map(int,args))
            elif key == 'origin':
                assert active and events[-1][2] is None
                events[-1][2] = args
            elif key == 'writes':
                assert active
                events[-1][1] = list(map(int,args))
                active = False
            else:
                rest.write(line)
                if key == 'collect':
                    assert not active
                    active = True
                    events.append([None,None,None])
    assert not active
    with (prior/'jobs.csv').open() as f:
        saved = list(csv.DictReader(f))
    current = [j for _,_,js in rows(reduced,[]) for j in js]
    out = []
    positions = []
    owners = {}
    for index, (j, old, (info,writes,origin)) in enumerate(zip(current,saved,events,strict=True)):
        for k,v in j.items():
            assert old[k] == str(v), (index,k,v,old[k])
        assert writes and len(writes) == 4 + len(OTHER)
        assert writes[3] == sum(writes[4:])
        if j['result']:
            assert info and len(info) == 8 + j['n']*16
        if not j['opaque']:
            if j['good']:
                assert not any(info)
            continue
        assert j['n']==1 and info
        reasons = dict(zip(FIELDS,info,strict=True))
        values = dict(zip(WRITES,writes[:4],strict=True))
        module, start, end, refs, *slots = origin
        assert int(end)-int(start) == j['size'] and len(slots) == reasons['roots']
        # Runtime binding keys have local meaning. Normalize by first mention
        # in the filtered subsequence, breaking ties by the original slot order.
        ranks = owners.setdefault((j['pass_id'],j['file']), {})
        normalized = []
        for slot in slots:
            key, src, dst = slot.split('.')
            owner = ranks.setdefault(key, len(ranks))
            normalized.append(f'{owner}.{src}.{dst}')
        changes = [f'{k}={v}' for k,v in zip(OTHER,writes[4:],strict=True) if v]
        positions.append(dict(index=index, module=module, start=start, end=end, refs=refs,
                              slots=' '.join(normalized), details=' '.join(changes)))
        reason = '+'.join(k for k in BLOCKERS if reasons[k])
        assert reason
        out.append(dict(index=index, pass_id=j['pass_id'], file=j['file'], wave=j['wave'],
                        first=j['first'],reason=reason, **reasons, **values))
    save(folder/'causes.csv',out)
    save(folder/'positions.csv',positions)
    print('matched',len(current),'jobs')


def shared(sources):
    # Connected components using only captured value slots. Other edges
    # may exist, including dependencies on jobs outside this subset.
    parent = list(range(len(sources)))

    def find(x):
        while x != parent[x]:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    first = {}
    uses = Counter()
    for i, loc in enumerate(sources):
        for slot in loc['slots'].split():
            owner, src, _ = slot.split('.')
            key = owner, src
            uses[key] += 1
            parent[find(i)] = find(first.setdefault(key, i))
    sizes = Counter(find(i) for i in range(len(sources)))
    return dict(slots=len(first), max_uses=max(uses.values(), default=0),
                components=len(sizes), largest=max(sizes.values(), default=0))


def summarize(folder):
    with (folder/'causes.csv').open() as f:
        records = list(csv.DictReader(f))
    with (prior/'jobs.csv').open() as f:
        saved = list(csv.DictReader(f))
    assert [int(r['index']) for r in records] == [i for i,r in enumerate(saved) if int(r['opaque'])]
    with (folder/'positions.csv').open() as f:
        locations = {x['index']: x for x in csv.DictReader(f)}
    assert list(locations) == [r['index'] for r in records]
    for r in records:
        item = locations[r['index']]
        assert int(item['end']) - int(item['start']) == int(saved[int(r['index'])]['size'])
        assert len(item['slots'].split()) == int(r['roots'])
        assert sum(int(t.split('=')[1]) for t in item['details'].split()) == int(r['other'])
    # Even matching module, position and slot numbers cannot authorize reuse.
    # Neither ownership identity nor the contents of their plans are present.
    alignment = []
    for p in ('1','2'):
        def fields(r):
            return {k:v for k,v in r.items()
                    if k not in ('index','file','wave','t1','t2','t3')}
        slices = [[r for r in records if r['pass_id']==p and r['file']==str(i)]
                  for i in range(3)]
        for i,subset in enumerate(slices):
            pairs = list(zip(slices[0], subset))
            sources = [locations[b['index']] for b in subset]
            locs = [(locations[a['index']],locations[b['index']]) for a,b in pairs]
            by_site = {(a['module'],a['start'],a['end']):a for a in map(lambda r: locations[r['index']], slices[0])
                       if a['module']!='-'}
            overlap = [(by_site[k],b) for b in sources
                       if (k:=(b['module'],b['start'],b['end'])) in by_site]

            def same(a,b):
                return a['module'] != '-' and all(a[k]==b[k] for k in ('module','start','end'))
            shifts = {int(a['wave'])-int(b['wave']) for a,b in pairs}
            matched = sum(fields(a)==fields(b) and
                          fields(saved[int(a['index'])])==fields(saved[int(b['index'])])
                          for a,b in pairs)
            times = [sum(int(saved[int(r['index'])][t]) for r in subset)
                     for t in ('t1','t2','t3')]
            alignment.append(dict(pass_id=p,file=i,n=len(subset),matched=matched,
                                  wave_delta=shifts.pop() if len(shifts)==1 else '',
                                  bundled=sum(x['module']!='-' for x in sources),
                                  sites=len({(x['module'],x['start'],x['end']) for x in sources
                                             if x['module']!='-'}),
                                  owners=len({slot.split('.')[0] for x in sources
                                              for slot in x['slots'].split()}),
                                  **shared(sources),
                                  overlap=len(overlap),
                                  overlap_details=sum(a['details']==b['details'] for a,b in overlap),
                                  overlap_refs=sum(a['refs']==b['refs'] for a,b in overlap),
                                  same_source=sum(same(a,b) for a,b in locs),
                                  same_slots=sum(same(a,b) and a['slots']==b['slots'] for a,b in locs),
                                  same_refs=sum(same(a,b) and a['refs']==b['refs'] for a,b in locs),
                                  same_details=sum(same(a,b) and a['details']==b['details'] for a,b in locs),
                                  same_all=sum(same(a,b) and fields(a)==fields(b) for a,b in locs),
                                  ns=median(times),low=min(times),high=max(times)))
    save(folder/'alignment.csv',alignment)
    summary = []
    for p in ('1','2'):
        entries = [r for r in records if r['pass_id']==p]
        for reason in ['all', *sorted(set(r['reason'] for r in entries))]:
            subset = [r for r in entries if reason=='all' or r['reason']==reason]
            counts = Counter()
            for r in subset:
                job = saved[int(r['index'])]
                for k in ('pass_id','file','wave','first'):
                    assert r[k] == job[k]
                assert r['reason']=='+'.join(k for k in BLOCKERS if int(r[k]))
                counts.update({k:int(r[k]) for k in FIELDS+WRITES})
                details = locations[r['index']]['details']
                counts.update({k:int(v) for k,v in (t.split('=') for t in details.split())})
                counts['writes'] += any(int(r[k]) for k in WRITES)
                counts['active'] += any(int(r[k]) for k in ('active_cells','chosen','local_count','cps'))
            times = [sum(int(saved[int(r['index'])][t]) for r in subset) for t in ('t1','t2','t3')]
            summary.append(dict(pass_id=p,reason=reason,n=len(subset),ns=median(times),
                                low=min(times), high=max(times),**counts))
    save(folder/'causes-summary.csv',summary)


if __name__ == '__main__':
    folder = Path(sys.argv[1])
    if (folder/'events').exists():
        extract(folder)
    summarize(folder)

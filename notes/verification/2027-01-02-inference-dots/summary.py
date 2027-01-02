"""Check the recorded totals and summarize by check and by projection."""
from collections import Counter, defaultdict
import csv
from pathlib import Path
from statistics import median
import sys

root = Path(sys.argv[1])


def load(name):
    with (root / (name + '.csv')).open() as f:
        return [{k: int(v) if v.lstrip('-').isdigit() else v for k, v in r.items()} for r in csv.DictReader(f)]


pairs = load('pairs')
costs = load('costs')
series = load('series')
assert len(pairs)*(len(costs)//43) == len(series)
lookup = {(p['case'],p['first']):p for p in pairs}
assert len(lookup)==len(pairs)
print('pairs',len(pairs))
print('by case',Counter(p['case'] for p in pairs))
print('by observed branches',Counter(p['kind'] for p in pairs).most_common(14))
print('by site count',Counter(p['dots'] for p in pairs).most_common(8))
print('by status',Counter((p['same_frame'],p['direct'],p['final'],p['answer']) for p in pairs))
print("partial",sum(r["picked"] < r["dots"] for r in pairs))
print("multiple expansions",sum(max(r["p_expansions"],r["q_expansions"])>1 for r in pairs))
print("both merge and split",sum(min(r["merges"],r["splits"])>0 for r in pairs))
print("split with defaults",sum(r["splits"]>0 and r["defaults"]>0 for r in pairs))
print("fewer expansions with split",sum(r["splits"]>0 and r["p_expansions"]>r["q_expansions"] for r in pairs))
print("split in both comparisons",sum(r["first_splits"]>0 and r["splits"]>0 for r in pairs))
print('usual names', Counter(p['names'] for p in pairs).most_common(12))
for key in list(pairs[0])[12:]:
    if isinstance(pairs[0][key],int):
        print(key,'nonzero',sum(r[key]>0 for r in pairs),'sum', sum(r[key] for r in pairs if r[key]>=0))
print('grew',sum(p['ordinary']>p['base'] for p in pairs))
print('no class change',sum(p['merges']==p['splits']==0 for p in pairs))
print('no class comparison',sum(p['merges']<0 for p in pairs))
print('inputs',sum((Counter({k:v for k,v in p.items() if k!='case'}) for p in load('inputs')),Counter()))

runs = range(1,1+len(costs)//43)
total=defaultdict(Counter)
for c in costs:
    total[c['run']].update({k:v for k,v in c.items() if k not in ('case','run','frames')})
for r in runs:
    total[r]['both'] = total[r]['p'] + total[r]['q']
    total[r]['all_three'] = total[r]['both'] + total[r]['copy']
    assert total[r]['both']==sum(c['p']+c['q'] for c in series if c['run']==r)
    for side in ('p','q'):
        assert total[r][side]==sum(v for k,v in total[r].items() if k.startswith(side+'_'))


def ms(ns):
    return f'{median(ns)/1e6:7.2f} [{min(ns)/1e6:6.2f}, {max(ns)/1e6:6.2f}]'


print('thread ms median [min, max], share of check')
for k in total[1]:
    values=[total[r][k] for r in runs]
    if sum(values):
        print(f'{k:17}',ms(values),f'{sum(values)/sum(total[r]["check"] for r in runs):6.2%}')
print('by observed branches: pairs and ms for copy plus both solves')
per=defaultdict(Counter)
for entry in series:
    row=lookup[entry['case'],entry['first']]
    per[row['kind']][entry['run']]+=entry['p']+entry['q']+entry['copy']
for kind,c in sorted(per.items(),key=lambda item:-sum(item[1].values()))[:12]:
    print(kind, sum(row['kind']==kind for row in pairs),ms([c[r] for r in runs]))

# Retrospective buckets. Equal final partitions alone do not authorize reuse.
blocked = 'elements defaults shared indexed_writes calls indexed numeric comparisons old_old'.split()
def stable(r):
    return r['merges'] == r['splits'] == 0

print('subsets (may overlap), pooled share of check')
for title, keep in [
    ('stable', stable),
    ('stable filtered', lambda r: stable(r) and r['direct'] and r['final'] and not any(r[k] for k in blocked)),
    ('split', lambda r: r['splits'] > 0),
    ('merge', lambda r: r['merges'] > 0),
    ('non-final', lambda r: not r['final']),
    ('direct final', lambda r: r['direct'] and r['final']),
    ('defaults', lambda r: r['defaults']),
    ('indexed writes', lambda r: r['indexed_writes']),
    ('both flags', lambda r: r['defaults'] and r['indexed_writes']),
    ('cut twice', lambda r: r['p_cut'] and r['q_cut']),
    ('continuation twice', lambda r: r['p_continuation'] and r['q_continuation']),
    ('four aligns', lambda r: all(r[p+'_'+k+'_align'] for p in ('p','q') for k in ('cut','continuation'))),
    ('only demand', lambda r: r['kind'] == 'demand' and r['picked'] == r['dots']),
]:
    group = {key for key, r in lookup.items() if keep(r)}
    members = [c for c in series if (c['case'], c['first']) in group]
    shares = [sum(c[k] for c in members) / sum(t['check'] for t in total.values()) for k in ('copy', 'p', 'q')]
    print(title, len(group), 'copy %.3f%% p %.3f%% q %.3f%%' % tuple(s*100 for s in shares))

print('inclusive time in cut or continuation within each solve')
for side in ('p', 'q'):
    for part in ('cut', 'continuation'):
        k = side + '_' + part
        elapsed = [sum(c[k] for c in series if c['run']==r) for r in runs]
        print(k, ms(elapsed), f'{sum(elapsed)/sum(total[r]["check"] for r in runs):6.2%}')

gates = load('gates')
assert [(p['case'],p['first']) for p in pairs] == [(p['case'],p['first']) for p in gates]
for s in ('p','q'):
    repeated = [g[s] for p,g in zip(pairs,gates) if p[s+'_cut_cases']]
    print('repeated', s, len(repeated), Counter(repeated))
    print('write attempts', s, Counter(tag for row in repeated for tag in row.split('+') if '/writes.' in tag))
    print('first gate in repeated', s, Counter(t.split('+')[0] for t in repeated))
    for gate in ('leaves.source', 'cut.writes', 'writes.operator'):
        matches = [p for p,g in zip(pairs,gates) if p[s+'_cut_cases'] and gate in g[s]]
        ids = {(p['case'],p['first']) for p in matches}
        selected = [e for e in series if (e['case'],e['first']) in ids]
        ratio = sum(e[s+'_continuation'] for e in selected)/sum(t['check'] for t in total.values())
        print(s, gate, len(matches), 'nonempty match', sum(p[s+'_cut_nonempty'] for p in matches),
              'continuation', f'{ratio:.3%}')

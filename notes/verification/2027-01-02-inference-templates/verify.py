"""Invariants of the projection and regression checks for the saved tables."""
from collections import Counter
import csv
from pathlib import Path
import sys
from events import Names, Scope, checks, exclusive, expression
from predict import keys, simulate, Table
from split import Paths, dispatch


def aliases():
    def pair(x, y):
        names = Names()
        names.add('read', x, 'r0')
        names.add('read', y, 'r0')
        return names
    a, b, c = pair('p1','p1'), pair('p2','p2'), pair('p1','p2')
    assert a.canonical == b.canonical != c.canonical
    assert a.erased == b.erased == c.erased
    a.add('R', 'r1')
    a.add('pop', 'r1')
    a.add('R', 'r1')
    a.add('P', 'p0')
    a.add('D', 'd0')
    assert a.canonical[2:] == [('R', ('R',0)), ('pop', ('R',0)),
                               ('R', ('R',1)), ('P', ('P',0)), ('D', ('D',0))]
    try:
        a.add('R','r1')
    except ValueError:
        pass
    else:
        raise AssertionError('unobserved reuse')


def timing():
    a = Scope('W', [], 0, None, 3, children=[1])
    b = Scope('E', [], 1, a, 3, children=[2])
    c = Scope('S', [], 2, b, 3)
    r = [('W',3,100), ('E',3,90), ('S',3,70)]
    assert exclusive([a,b,c], [r]*4) == [(10,)*4, (20,)*4, (70,)*4]
    try:
        exclusive([a,b,c], [r]*3+[r[:2]+[('E',3,70)]])
    except AssertionError:
        pass
    else:
        raise AssertionError('admitted a different nesting')


def online():
    # Both nested expressions share a key. Neither may train the other.
    frames = [Scope('E', '0 9 Test r0 0 0'.split(), i, None, i+1,
                    ops=[('0','P','p9')], out=('0','p9:0:None','0'), front=('4',))
              for i in range(5)]
    frames[0].end = 2
    frames[1].parent = frames[0]
    frames[3].out = ('0','-','0')
    counts = Counter()
    def record(key, ns, count, table=None):
        if table is None:
            counts[key[2:]] += 1
    simulate((1,0), frames, [()]*5, record, {}, {})
    for view in ['guard','front','site']:
        assert [counts[view,x] for x in ('cold','hit','wrong','blocked')] == [2,1,1,1]


def branching():
    paths, table, edges = Paths(), Table(), {}
    def test(marker):
        seq = (('R',), ('child',marker), ('R',), ('return',))
        pending = []
        outcomes = list(dispatch('g', seq, edges, table, paths, pending))
        for obj, key, value in pending:
            obj.publish(key, value)
        for mode in ('whole','child','apply','adaptive','twice'):
            assert sum(n for m, _, n in outcomes if m == mode) == 2
        return [r for m,r,n in outcomes if m == 'twice']
    assert test('x') == ['cold']
    assert test('y') == ['blocked']
    assert test('x') == ['hit', 'blocked']
    assert test('x') == ['hit', 'hit']
    assert test('z') == ['hit', 'cold']


def alias_trace(path):
    seen = []
    with open(path) as stream:
        for case, frames in checks(stream):
            seen.append(case)
            selected = []
            for f in frames:
                if f.tag != 'E' or not (owner := f.ancestor('C')) or owner.args[0] != f.args[1]:
                    continue
                x = expression(f)
                if not isinstance(x,str) and x[1] == 'read read infix P flow flow request'.split():
                    selected.append((f,x[0]))
            assert len(selected) == 3
            assert len({tuple(x.erased) for _,x in selected}) == 1
            shape = [tuple(x.canonical) for _,x in selected]
            guard = [keys(f)[-1] for f,_ in selected]
            assert shape[0] == shape[2] != shape[1]
            assert guard[0] == guard[2] != guard[1]
    assert seen == [(1,0),(2,0)]


def saved(folder):
    with (folder/'summary.csv').open() as stream:
        data = {(r['pass'], r['size'], r['level'], r['group']): int(r['calls'])
                for r in csv.DictReader(stream)}
    with (folder/'operations.csv').open() as stream:
        ops = sum(int(r['count']) for r in csv.DictReader(stream))
    with (folder/'detail.csv').open() as stream:
        assert ops == sum(int(r['ops']) for r in csv.DictReader(stream) if r['level']=='eligibility')
    for p in ['1','2']:
        for size in ('all','large','rest'):
            def n(level, group):
                return data.get((p,size,level,group), 0)
            assert n('scope','E') == n('visit','new') + n('visit','revisit') > 0
            assert n('facts','repeat') <= n('recipe','repeat') <= n('eligibility','nonempty')
            for key in ('site','front','guard'):
                assert n(key,'visits') == n('scope','E')
                assert sum(n(key,g) for g in ('cold','blocked','offered')) == n(key,'visits')
                assert n(key,'hit') + n(key,'wrong') == n(key,'offered')
    with (folder/'split.csv').open() as stream:
        rows = {(r['pass'],r['size'],r['mode']):r for r in csv.DictReader(stream)}
    assert len(rows) == 30
    totals = Counter()
    with (folder/'families.csv').open() as stream:
        for r in csv.DictReader(stream):
            for column in ['segments','ops']:
                totals[r['pass'],r['size'],column] += int(r[column])
    for (p,size,col), n in totals.items():
        assert int(rows[p,size,'apply']['hit' if col == 'segments' else 'hit_ops']) == n
    with (folder/'infix.csv').open() as stream:
        for r in csv.DictReader(stream):
            assert 0 <= int(r['mixed_graphs']) <= int(r['graphs'])
            assert int(r['graphs']) <= int(r['direct']) + int(r['delayed'])
    for (p,size,mode),r in rows.items():
        assert r['ops'] == rows[p,size,'whole']['ops']
        for field,suffix in [('ops','_ops'),('probes','')]:
            assert int(r[field]) == sum(int(r[k+suffix]) for k in ('blocked','cold','hit','wrong'))


if __name__ == '__main__':
    aliases()
    timing()
    online()
    branching()
    saved(Path(__file__).resolve().parent)
    if len(sys.argv) == 2:
        alias_trace(sys.argv[1])

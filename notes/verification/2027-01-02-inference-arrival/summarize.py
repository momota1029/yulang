"""Sum per-file counts. Empty prefixes never contribute predictions."""
import csv
from collections import Counter
from pathlib import Path
from statistics import median
import sys

from analyze import cuts
from propagate import test


def read(path):
    with path.open() as f:
        return list(csv.DictReader(f))


def groups(folder, filename, labels):
    rows = read(folder/(filename+'.csv'))
    by_key = {(int(r['pass']), int(r['case']), r.get('cut')):r for r in rows}
    assert len(rows) == len(by_key) == 86 * len(labels)
    columns = [k for k in rows[0] if k not in ('pass','case','cut')]
    with (folder/(filename+'-summary.csv')).open('w') as f:
        out = csv.writer(f, lineterminator='\n')
        out.writerow(['pass','size', *(['cut'] if labels[0] else []),*columns])
        for p in (1,2):
            for size,subset in [('all',range(43)),('large',range(3)),('rest',range(3,43))]:
                for tag in labels:
                    totals = Counter()
                    for i in subset:
                        r = by_key[p,i,tag]
                        totals.update({k:int(r[k] or '0') for k in columns})
                    out.writerow([p,size,*([tag] if tag else []),*(totals[k] for k in columns)])


def timing(folder):
    rows = read(folder/'handoff.csv')
    units = read(folder/'counts-summary.csv')
    assert len(rows) == 24
    with (folder/'handoff-summary.csv').open('w') as f:
        out = csv.writer(f, lineterminator='\n')
        out.writerow('group policy batch clock components messages delta_ms min_ms max_ms us_per_component min_us max_us'.split())
        for p,group in enumerate(('cold','warm'),1):
            stats, = (r for r in units if r['pass'] == str(p) and r['size'] == 'all')
            assert len({r['checksum'] for r in rows if r['group']==group}) == 1
            for policy in ('block','spin'):
                for width in ('component','32'):
                    selected = [r for r in rows if (r['group'],r['policy'],r['batch'])==(group,policy,width)]
                    assert [int(r['pair']) for r in selected] == [1,2,3]
                    packets, = {int(r['messages']) for r in selected}
                    for r in selected:
                        assert (r['components'],r['empty_components'],r['edges']) == (
                            stats['start'],stats['empty'],stats['sent'])
                    n = int(stats['start'])
                    for clock in ('wall','cpu'):
                        values = [int(r['delta_'+clock+'_ns']) for r in selected]
                        assert all(v == int(r['offload_'+clock+'_ns']) - int(r['direct_'+clock+'_ns'])
                                   for v,r in zip(values,selected))
                        out.writerow([group,policy,width,clock,n,packets,
                                      *(f'{f(values)/d:.4f}' for d in (1e6, n*1e3)
                                        for f in (median,min,max))])


def kernel(folder, label, rounds, pairs):
    rows = read(folder/(label+'.csv'))
    units = read(folder/'counts-summary.csv')
    assert len(rows) == 4*pairs
    with (folder/(label+'-summary.csv')).open('w') as f:
        out = csv.writer(f, lineterminator='\n')
        out.writerow('group width clock graphs batches visits direct_ms paired_ms delta_pct min_pct max_pct faster'.split())
        for p,group in enumerate(('cold','warm'),1):
            stats, = (r for r in units if r['pass']==str(p) and r['size']=='all')
            for width in ('1','32'):
                group_rows = [r for r in rows if (r['group'],r['width'])==(group,width)]
                assert [int(r['pair']) for r in group_rows] == list(range(1,pairs+1))
                batches, = {r['batches'] for r in group_rows}
                for r in group_rows:
                    assert (r['graphs'],r['visits']) == (stats['active'],stats['visits'])
                for clock in ('wall','cpu'):
                    def series(which):
                        return [int(r[which+'_'+clock+'_ns'])/(rounds*1e6) for r in group_rows]
                    a,b = series('direct'),series('paired')
                    delta = [100*(y/x-1) for x,y in zip(a,b)]
                    out.writerow([group,width,clock,stats['active'],batches,stats['visits'],
                                  f'{median(a):.4f}',f'{median(b):.4f}',
                                  *(f'{fn(delta):+.2f}' for fn in (median,min,max)),
                                  sum(x<0 for x in delta)])


def verify(folder):
    totals = read(folder/'counts.csv')
    stats = {(r['pass'],r['case']):r for r in totals}
    for row in read(folder/'prefix.csv'):
        data = stats[row['pass'],row['case']]
        def n(k):
            return int(row[k])
        assert n('cold') == n('read') <= int(data['visits'])
        assert n('known_writes') <= n('known_demand') <= n('plain_reads') <= n('read_before') <= n('read')
        assert n('sampled') == sum(n(k) for k in ('reused','raw','seed','edge'))
        assert n('remaining') + n('saved') == n('cold')
        assert n('confirmed') == n('plain') - n('discarded')
        if row['cut'] == 'start':
            assert n('sampled') + n('aborted') == int(data['start'])
        if row['cut'] in ('start','body','solve'):
            assert n('sampled') == int(data['upper'])
            assert n('cold') == int(data['visits'])


if __name__ == '__main__':
    test()
    dest = Path(sys.argv[1])
    groups(dest,'counts',[None])
    groups(dest,'prefix',cuts)
    groups(dest,'alarms',[None])
    timing(dest)
    kernel(dest,'kernel',1,3)
    kernel(dest,'repeat',16,5)
    kernel(dest,'second',16,5)
    verify(dest)

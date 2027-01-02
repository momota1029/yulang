"""One process per pair member. Prime file caches, never reuse a Prelude across samples."""
import csv
import os
from pathlib import Path
from statistics import median
import subprocess
import sys


def collect(folder, candidate, samples):
    cpu, = os.sched_getaffinity(0)
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow('cpu run first build pass case cpu_ns wall_ns'.split())
    for i in range(samples + 1):
        builds = ['base', candidate]
        if i % 2 == int('--reverse' in sys.argv[4:]):
            builds.reverse()
        for build in builds:
            out = subprocess.check_output([folder/build, '--sample'], timeout=90, text=True)
            for line in out.splitlines():
                mark,p,k,t,w = line.split()
                assert mark == 'CASE'
                writer.writerow([cpu,i,builds[0],build,p,k,t,w])
            sys.stdout.flush()


def summarize():
    data = {}
    for row in csv.DictReader(sys.stdin):
        key = row['build'], int(row['run']), int(row['pass']), int(row['case'])
        assert key not in data
        data[key] = row
    runs = max(k[1] for k in data)
    candidate, = {k[0] for k in data} - {'base'}
    assert runs >= 3 and len(data) == 2*(runs+1)*86
    out = csv.writer(sys.stdout, lineterminator='\n')
    out.writerow('pass inputs clock candidate base_ms trial_ms delta_pct min_pct max_pct faster pairs'.split())
    sizes = {'all':range(43),'large':range(3),'rest':range(3,43),'algebra':[30]}
    for p in (1,2):
        for name, cases in sizes.items():
            for clock in ['cpu','wall']:
                def series(build):
                    return [sum(int(data[build,r,p,i][clock+'_ns']) for i in cases)/1e6
                            for r in range(1,runs+1)]
                a,b = series('base'),series(candidate)
                change = [(y/x-1)*100 for x,y in zip(a,b)]
                out.writerow([p,name,clock,candidate,f'{median(a):.4f}',f'{median(b):.4f}',
                              *(f'{f(change):+.3f}' for f in [median,min,max]),
                              sum(x<0 for x in change),runs])


if __name__ == '__main__':
    if len(sys.argv) == 1:
        summarize()
    else:
        collect(Path(sys.argv[1]),sys.argv[2],int(sys.argv[3]))

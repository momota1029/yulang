"""A provisional scalar contradiction on the prefix, with no diagnostic commitment."""
from collections import Counter
import csv
from pathlib import Path
import sys

from analyze import cuts
from propagate import propagate, down
from read import cases


def conflicts(image):
    edges = image.candidates()
    lo = propagate(image.lower,edges,False)
    hi = propagate(image.upper,edges)
    return sum((down(lo[v]) & down(hi[v])) != down(lo[v]) for v in lo)


def report(tape, focus, out):
    files = sorted(focus.glob('*.yu')) if focus else []
    keys = []
    with out.open('w') as f:
        table = csv.writer(f, lineterminator='\n')
        table.writerow(['pass','case','components', *cuts])
        for (p,i),components in cases(tape):
            keys.append((p,i))
            name = files[i].name if focus else i
            # Count distinct component trials with any alarm at each cut.
            stats = Counter()
            seen = set()
            for c in components:
                for tag in cuts:
                    if tag in c.images:
                        seen.add(tag)
                        stats[tag] += int(conflicts(c.images[tag]) > 0)
            table.writerow([p,name,len(components),*(stats[k] if k in seen else '' for k in cuts)])
    expected = [(0,i) for i in range(len(files))] if focus else [
        (p,i) for p in (1,2) for i in range(43)]
    assert keys == expected


if __name__ == '__main__':
    folder = Path(sys.argv[1])
    report(folder/'focus.events', folder/'focus', folder/'examples.csv')
    report(folder/'events', None, folder/'alarms.csv')

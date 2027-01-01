"""Compare training orders and pages containing selected symbol starts."""
from pathlib import Path
import subprocess
import sys

root = Path(sys.argv[1])


def layout(binary, names):
    symbols = subprocess.check_output(["nm", "-n", binary], text=True)
    locations = {}
    for line in symbols.splitlines():
        parts = line.split()
        if len(parts) == 3 and parts[2] in names:
            locations[parts[2]] = int(parts[0], 16)
    return len(locations), len({x // 4096 for x in locations.values()})


print('variant', 'selected', 'shared', 'common_different_rank', 'binary', 'found', 'pages', sep='\t')
for left, right in [('after', 'normal'), ('before', 'latest')]:
    orders = [(root / v / 'full.txt').read_text().splitlines() for v in (left, right)]
    common = set(orders[0]).intersection(orders[1])
    changed = sum(x != y for x, y in zip(*[[n for n in s if n in common] for s in orders], strict=True))
    for v, names in zip((left, right), orders):
        for exe in ('yuami', 'yuami-ordered', 'run-cold-base', 'run-cold-full'):
            print(v, len(names), len(common), changed, exe, *layout(root / v / exe, set(names)), sep='\t')

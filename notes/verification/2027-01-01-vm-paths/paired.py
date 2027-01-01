"""Warm runs only. Pair each block of 16 calls within the same session."""
from collections import defaultdict
import csv
from pathlib import Path
from statistics import median
import sys

root = Path(sys.argv[1]) / 'timing'
print('comparison', 'group', 'case', 'min_session', 'median', 'max_session', 'cpu', sep='\t')
for folder in sorted(root.iterdir()):
    for group in ('paths', 'warm', 'daily', 'repeated'):
        file = folder / (group + '.csv')
        if not file.exists():
            continue
        items = defaultdict(dict)
        with file.open() as f:
            for row in csv.DictReader(f):
                if int(row['group']) >= 0:
                    key = int(row['session']), int(row['group']), row['engine']
                    items[row['case']][key] = row
        for name, data in sorted(items.items()):
            assert len(data) == 36

            def sessions(field):
                def ratio(s, ix):
                    return float(data[s, ix, 'base'][field]) / float(data[s, ix, 'jit'][field])
                return [median(ratio(s, ix) for ix in range(6)) for s in range(3)]

            values = sessions('median_ns')
            cpu = median(sessions('median_cpu_ns'))
            print(folder.name, group, name,
                  *(round(v, 5) for v in (min(values), median(values), max(values), cpu)), sep='\t')

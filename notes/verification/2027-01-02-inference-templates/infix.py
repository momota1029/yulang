"""Count both outcomes of the nominal-method check, including aborted attempts."""
from collections import Counter, defaultdict, deque
import csv
import sys

groups = defaultdict(Counter)
window = deque(maxlen=3)
with open(sys.argv[1]) as stream:
    for line in stream:
        if line.startswith('CASE '):
            _, _, p, case = line.split()
            window.clear()
        window.append(line)
        if len(window) != 3 or not window[0].startswith('OP '):
            continue
        _, graph, op, *args = window[0].split()
        if op != 'infix':
            continue
        method = args[-1]
        assert method.startswith('Some("') and method.endswith('")')
        delayed = window[2].startswith(f'OP {graph} delay ')
        if delayed:
            assert window[1].startswith(f'OP {graph} P ')
        groups[int(p), int(case), method[6:-2]][graph, delayed] += 1

out = csv.writer(sys.stdout, lineterminator='\n')
out.writerow('pass case method direct delayed graphs mixed_graphs'.split())
for key, data in sorted(groups.items()):
    graphs = {g for g,b in data}
    direct, delayed = (sum(data[g,b] for g in graphs) for b in [False, True])
    mixed = sum(bool(data[g,False] and data[g,True]) for g in graphs)
    out.writerow([*key,direct,delayed,len(graphs),mixed])

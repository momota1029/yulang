"""Count one sample per matching scope, including inlined frames on the stack."""
from collections import Counter, defaultdict
import csv
import json
from pathlib import Path
import sys

p = Path(sys.argv[1])
sys.path.insert(0, sys.argv[2])
from stacks import records

symbols = {int(k): v for k, v in json.loads((p / 'stack.json').read_text()).items()}
rows = 'yu_core::effect::nominal::syntax::script::rows::'
graph = f'<{rows}graph::Graph>::'
tags = {
    '<yu_core::effect::nominal::syntax::script::Driver>::expand_call': 'expand_call',
    rows+'source::solve_component': 'solve_component',
    f'<{rows}source::Source>::expr': 'expr',
    f'<{rows}source::Source>::local_functions': 'local_functions',
    f'<{rows}graph::width::Width>::align': 'width.align',
    f'<{rows}graph::width::Width>::finish': 'width.finish',
    f'<{rows}graph::envelope::Envelope>::build': 'envelope.build',
}
for name in ('solve_from solve_defaults solve_inner solve_cut_from solve_continuation '
             'default_prefix prepare_literals solve_writes solve_linked_bounds replay_defaults resume_defaults '
             'prepare_shapes align_with_cut expand_shapes finish_values_from '
             'decision_probe snapshot resolve_operators').split():
    tags[graph+name] = name


def labels(frames):
    found = {tags[fn] for fn, path in frames if fn in tags}
    # Some inlined functions resolve to an unqualified name.
    for fn,path in frames:
        if '/script/rows/graph/' not in path:
            continue
        file = path.rsplit('/graph/',1)[1].split(':')[0]
        if file=='default_shapes.rs' and fn in ('solve_continuation','solve_linked_bounds','resume_defaults','replay_defaults'):
            found.add(fn)
        if (file,fn) in (('envelope/writes.rs','solve_writes'),('joins.rs','prepare_literals')):
            found.add(fn)
        if (file,fn)==('width.rs','align'):
            found.add('width.align')
    if any(path.startswith('rowan-') for _,path in frames):
        found.add('rowan')
    return found


at = {pc: labels(frames) for pc,frames in symbols.items()}
def nearest(pc):
    for fn,path in symbols.get(pc, ()):
        _, marker, relative = path.partition('/syntax/script/rows/')
        if marker:
            return relative
    return None


locations = {pc: nearest(pc) for pc in symbols}
by_file = defaultdict(Counter)
lines = Counter()
counts = [Counter() for _ in range(4)]
for window,case,status,flags,pcs in records(p,'stack'):
    found = {'samples'}
    if status:
        found.add('truncated' if status == 1 else 'broken')
    if pcs[0] not in symbols:
        found.add('outside')
    elif symbols[pcs[0]][0][0].lstrip('_').startswith('mi_'):
        found.add('mimalloc')
    for pc in pcs:
        if pc in at:
            found.update(at[pc])
    for part in ('solve_cut_from','solve_continuation','solve_from'):
        if part in found:
            for child in ('expand_shapes','finish_values_from','snapshot','mimalloc','solve_writes'):
                if child in found:
                    found.add(part+'+'+child)
    counts[window].update(found)
    if window and 'solve_from' in found:
        position = next((locations[pc] for pc in pcs if locations.get(pc)), 'unknown')
        name, _, line = position.partition(':')
        if name == 'shape.rs':
            lines[line] += 1
        for label in ('solve_from','solve_cut_from','solve_continuation','mimalloc'):
            by_file[name][label] += int(label in found)
out = csv.writer(sys.stdout,lineterminator='\n')
out.writerow(['scope','first','block1','block2','block3','warm','percent'])
for label,n in sorted(sum(counts[1:], Counter()).items(), key=lambda item: (-item[1], item[0])):
    out.writerow([label,*(c[label] for c in counts),n,round(100*n/sum(c['samples'] for c in counts[1:]),3)])

assert sum(c['solve_from'] for c in by_file.values()) == sum(c['solve_from'] for c in counts[1:])
with (p/'sites.csv').open('w') as f:
    writer = csv.writer(f, lineterminator='\n')
    cols = ['solve_from','solve_cut_from','solve_continuation','mimalloc']
    writer.writerow(['closest_rows_file', *cols])
    for name,c in sorted(by_file.items(),key=lambda row:(-row[1]['solve_from'],row[0])):
        writer.writerow([name, *(c[k] for k in cols)])

with (p/'shape.csv').open('w') as f:
    writer = csv.writer(f, lineterminator='\n')
    writer.writerow(['line','samples'])
    writer.writerows(sorted(lines.items(), key=lambda item: (-item[1],item[0])))

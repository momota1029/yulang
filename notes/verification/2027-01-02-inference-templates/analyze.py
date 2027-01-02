"""Compare observations *within* one check. Keys are complete tuples, not digests."""
from collections import Counter, defaultdict
import csv
from pathlib import Path
import sys
from predict import simulate
from events import checks, times, exclusive, expression

# The four timing columns hold sums, including warm-up at index zero.
stats = defaultdict(Counter)
patterns = defaultdict(Counter)
front = defaultdict(Counter)
examples = {}
ops = Counter()
case = None


def charge(group, ns, count=0, table=stats):
    row = table[group]
    row['calls'] += 1
    row['ops'] += count
    for i, v in enumerate(ns):
        row[str(i)] += v


def mode(f):
    owner = f.ancestor('C')
    if owner:
        return owner.args[0], tuple(owner.args[1:]), owner.out[0]
    return '-', (), '-'


class History:
    def __init__(self):
        self.first = {}

    def probe(self, level, key, site, owner, answer, f, ns, count):
        charge((*case, level, 'all'), ns, count)
        prev = self.first.get((level, key))
        if prev is None:
            self.first[level, key] = (site, owner, answer, f.start, f.end)
            return False
        prev_site, prev_owner, prev_answer, start, stop = prev
        if stop > f.start:
            return False   # Nested inside this candidate, unavailable at entry.
        charge((*case, level, 'repeat'), ns, count)
        if prev_site != site:
            charge((*case, level, 'other_site' if f.tag == 'E' else 'other_branch'), ns, count)
        if owner != '-' and prev_owner != '-' and owner != prev_owner:
            charge((*case, level, 'other_body'), ns, count)
        if answer != prev_answer:
            charge((*case, level, 'different'), ns, count)
            if level not in examples:
                examples[level] = (*case, start, f.start)
        return True


def collect(frames, costs):
    history = History()
    first = {}
    for f in frames:
        if f.tag == 'E':
            first.setdefault(f.args[1], f.start)
    # A completed operation can be used only after its exit. Parents
    # ending at the same boundary retire after their children.
    for f in sorted(frames, key=lambda x: (x.end, -x.start)):
        ns = costs[f.start]
        charge((*case, 'scope', f.tag), ns)
        if f.tag not in ('E', 'S'):
            continue
        owner, flags, status = mode(f)
        place = 'outside' if owner == '-' else 'local' if flags[0] == '1' else 'outer'
        charge((*case, 'where_' + f.tag, place), ns)
        if f.tag == 'S':
            shape, facts, probing, decision = f.states['in']
            answer = (f.out[1:], f.states['out'], tuple(f.decisions))
            base = (shape, facts)
            guarded = (base, probing, decision, f.args[1], flags)
            for level, key in [('structure', shape), ('bounds', base), ('context', guarded)]:
                history.probe(level, key, f.args[0], owner, answer, f, ns, 0)
            continue
        branch, site, kind, now, arm, marker = f.args
        fresh = first[site] == f.start
        charge((*case, 'visit', 'new' if fresh else 'revisit'), ns)
        record = expression(f)
        if isinstance(record, str):
            charge((*case, 'eligibility', record), ns)
            continue
        names, tags = record
        ops.update(tags)
        count = len(tags)
        charge((*case, 'eligibility', 'nonempty'), ns, count)
        shape = (kind, tuple(names.canonical))
        guarded = (shape, tuple(names.facts), arm, marker, flags)
        answer = f.out[1].partition(':')[2]
        history.probe('erased', (kind, tuple(names.erased)), site, owner, shape, f, ns, count)
        matched = history.probe('recipe', shape, site, owner, answer, f, ns, count)
        strict = history.probe('facts', guarded, site, owner, answer, f, ns, count)
        assert not strict or matched
        for level, hit in [('recipe', matched), ('facts', strict)]:
            if not hit:
                continue
            if fresh:
                charge((*case, level, 'new_site'), ns, count)
            if status in ('stop', 'error'):
                charge((*case, level, 'stopped_owner'), ns, count)
            if f.ancestor('U'):
                charge((*case, level, 'preview'), ns, count)
            if count >= 4:
                charge((*case, level, 'four_plus'), ns, count)
            charge((*case, level, 'in_' + place), ns, count)
        if matched and not strict:
            charge((*case, 'recipe', 'changed_facts_or_mode'), ns, count)
        # Aggregate by labels only for hotspot attribution. Never use the
        # printed prefix of the operation sequence to decide equality.
        name = '/'.join(tags[:12]) + ('/...' if count > 12 else '')
        key = (case[0], 'large' if case[1] < 3 else 'rest', kind, name)
        for tag, yes in [('all', True), ('recipe', matched), ('facts', strict)]:
            if yes:
                charge((*key, tag), ns, count, patterns)


def write(folder):
    def save(name, keys, data):
        with (folder / name).open('w') as file:
            w = csv.writer(file, lineterminator='\n')
            cols = ['calls', 'ops', '0', '1', '2', '3']
            w.writerow([*keys, *cols])
            for k, c in sorted(data.items()):
                w.writerow([*k, *(c[i] for i in cols)])
    save('guard.csv', ('pass','size','kind','result'), front)
    save('detail.csv', ('pass','case','level','group'), stats)
    top = set()
    for p in [1, 2]:
        for size in ['large', 'rest']:
            for label in ['all','facts']:
                x = [k for k in patterns if k[:2] == (p,size) and k[-1] == label]
                top.update(k[:-1] for k in sorted(x, key=lambda k: -patterns[k]['1']-patterns[k]['2']-patterns[k]['3'])[:15])
    save('patterns.csv', ('pass','size','kind','operations','group'),
         {k: v for k,v in patterns.items() if k[:-1] in top})
    with (folder/'operations.csv').open('w') as out:
        w = csv.writer(out, lineterminator='\n')
        w.writerow(['op','count'])
        w.writerows(ops.most_common())
    with (folder/'differences.csv').open('w') as out:
        w = csv.writer(out, lineterminator='\n')
        w.writerow(['level','pass','case','first','later'])
        w.writerows([[k,*v] for k,v in sorted(examples.items())])


if __name__ == '__main__':
    with open(sys.argv[2]) as file:
        clocks = times(file)
    found = []
    with open(sys.argv[1]) as file:
        for case, frames in checks(file):
            found.append(case)
            costs = exclusive(frames, clocks[case])
            collect(frames, costs)
            simulate(case, frames, costs, charge, front, examples)
    assert found == list(clocks) == [(p, i) for p in (1, 2) for i in range(43)]
    write(Path(sys.argv[3]))

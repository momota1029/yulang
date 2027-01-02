"""Optimistic two-worker overlap inside each solve_component, in ns.

Pair W with top-level S calls directly inside its own Y/K. Exclude time
inside nested components from both. No sharing across component boundaries.
"""
from collections import Counter
import csv
from statistics import median
import sys

fees = (0, 5, 20, 100)  # microseconds per chosen component


# The trigger sees only expr returns within W. Subtract elapsed time
# already known at the trigger. Open timers lack a start timestamp in
# the log. Their own (exclusive) time is optimistically left for later.
thresholds = (0, 1, 4, 16, 64)


class Component:
    def __init__(self):
        self.costs = [0]  # W, S1, S2, ...
        self.expressions = self.finished = 0
        self.triggers = {}

    def close(self, key, own):
        self.finished += own
        if key == 'E':
            self.expressions += 1
            if self.expressions in thresholds:
                self.triggers[self.expressions] = self.finished
        if key == 'W':
            assert self.finished == self.costs[0]


def component_costs(events):
    stack = []
    components = []

    def close_before(i):
        while stack and stack[-1][1] == i:
            key, _, owner, slot, own = stack.pop()
            assert own >= 0
            if slot == 0:
                owner.close(key,own)

    for i, (key, stop, ns) in enumerate(events):
        close_before(i)
        assert i < stop <= (stack[-1][1] if stack else len(events))
        parent, _, owner, slot, _ = stack[-1] if stack else (None,)*5
        if stack:
            stack[-1][4] -= ns
        if key == 'C':
            # Deduct a nested component once from each enclosing W or S
            # that directly owns it, never from a grandparent as well.
            if slot is not None:
                owner.costs[slot] -= ns
            owner = Component()
            components.append(owner)
            slot = None
        elif key == 'W' and parent == 'C':
            assert not owner.triggers
            owner.triggers[0] = 0
            slot = 0
            owner.costs[slot] = ns
        elif (key == 'S' and parent == 'K' and len(stack) >= 3
              and stack[-2][0] == 'Y' and stack[-3][0] == 'C'):
            assert slot is None
            slot = len(owner.costs)
            owner.costs.append(ns)
        stack.append([key, stop, owner, slot, ns])
    close_before(len(events))
    assert not stack
    return components


def trigger_costs(components):
    # Pay the fee even if we never enter the first eligible solve.
    data = {}
    for threshold in thresholds:
        chosen = [c for c in components if threshold in c.triggers]
        data[f'start_{threshold}'] = len(chosen)
        data[f'miss_{threshold}'] = sum(len(c.costs) == 1 for c in chosen)
        data[f'possible_{threshold}'] = sum(
            min(c.costs[0] - c.triggers[threshold], sum(c.costs[1:2])) for c in chosen)
    return data


def metrics(events, total):
    components = component_costs(events)
    costs = [c.costs for c in components]
    assert all(t >= 0 for c in costs for t in c)
    assert sum(map(sum,costs)) <= total
    data = dict(total=total, components=len(costs), solves=sum(len(c)-1 for c in costs),
                multiple=sum(len(c)>2 for c in costs), w=sum(c[0] for c in costs),
                first=sum(sum(c[1:2]) for c in costs), all=sum(sum(c[1:]) for c in costs))
    for label, end in [('first', 2), ('all', None)]:
        opportunities = [min(c[0],sum(c[1:end])) for c in costs]
        for us in fees:
            positive = [t - us*1000 for t in opportunities if t > us*1000]
            data[f'{label}_{us}_count'] = len(positive)
            data[f'{label}_{us}_gain'] = sum(positive)
    data.update(trigger_costs(components))
    assert data['possible_0'] == data['first_0_gain']
    return data


def cases(path):
    events = []
    key = None
    with open(path) as f:
        for line in f:
            if line.startswith('CASE '):
                if key is not None:
                    yield key, metrics(events,wall)
                p, i, _, wall = map(int,line.split()[1:])
                key = p, i
                events = []
            else:
                k, stop, ns = line.split()
                events.append((k,int(stop),int(ns)))
    yield key, metrics(events,wall)


def collect(paths):
    assert len(paths) == 4
    writer = csv.writer(sys.stdout, lineterminator='\n')
    for run,path in enumerate(paths):
        batch = list(cases(path))
        assert [k for k,_ in batch] == [(p,i) for p in (1,2) for i in range(43)]
        if not run:
            writer.writerow(['run','pass','case', *batch[0][1]])
        for key, data in batch:
            writer.writerow([run,*key,*data.values()])


def summarize():
    rows = list(csv.DictReader(sys.stdin))
    assert [(int(r['run']),int(r['pass']),int(r['case'])) for r in rows] == [
        (j,p,i) for j in range(4) for p in (1,2) for i in range(43)]
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow('pass size scope fee_us components solves multiple chosen w_ms s_ms gain_ms min_ms max_ms pct min_pct max_pct'.split())
    for p in (1,2):
        for group, subset in [('all', range(43)), ('large', range(3)), ('rest', range(3,43))]:
            runs = [Counter() for i in range(4)]
            for r in rows:
                if int(r['pass']) == p and int(r['case']) in subset:
                    runs[int(r['run'])].update({k:int(v) for k,v in r.items()})
            for key in ('components','solves','multiple'):
                assert len({r[key] for r in runs}) == 1
            def col(k):
                return [r[k] for r in runs[1:]]
            def ms(k):
                return f'{median(col(k))/1e6:.4f}'
            for label in ('first','all'):
                for us in fees:
                    gains = col(f'{label}_{us}_gain')
                    share = [100*g/t for g,t in zip(gains,col('total'))]
                    writer.writerow([p,group,label,us,runs[0]['components'],runs[0]['solves'],
                                     runs[0]['multiple'],median(col(f'{label}_{us}_count')),
                                     ms('w'),ms(label),
                                     *(f'{f(gains)/1e6:.4f}' for f in (median,min,max)),
                                     *(f'{f(share):.4f}' for f in (median,min,max))])


def self_test():
    # A nested component interrupts W, another interrupts S1. A nested
    # solve under S1 is already in S1's interval. The final S is external.
    events = [('C',11,190),('W',4,90),('C',4,30),('W',4,20),('Y',11,95),
              ('K',11,94),('S',10,70),('S',8,5),('C',10,20),('W',10,10),
              ('S',11,20),('S',12,50)]
    assert [c.costs for c in component_costs(events)] == [[60,50,20],[20],[10]]
    result = metrics(events,250)
    assert result['first_0_gain'] == 50 and result['all_0_gain'] == 60
    assert result['all_5_gain'] == 0
    assert result['start_0'] == 3 and result['miss_0'] == 2
    # E closes after N and an inner E. Child C has its own W interval.
    events = [('C',10,300),('W',7,160),('E',7,150),('N',4,20),
              ('C',6,40),('W',6,30),('E',7,60),
              ('Y',10,130),('K',10,125),('S',10,120)]
    result = metrics(events,320)
    assert result['possible_0'] == 120 and result['possible_1'] == 40
    assert result['start_1'] == 1 and result['start_4'] == 0


if __name__ == '__main__':
    self_test()
    if sys.argv[1:]:
        collect(sys.argv[1:])
    else:
        summarize()

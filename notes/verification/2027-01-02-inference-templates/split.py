"""Measure continuations, restricted to completed nonempty OperatorChain traces."""
from collections import Counter, defaultdict
import csv
import sys
from events import checks, expression
from predict import keys, Table


cuts = {
    'whole': set(),
    'child': {'child'},
    'apply': {'child', 'pop', 'call'},
}
# Score exactly the same op positions in every strategy. Count probes even
# for a segment with zero scored ops, e.g. two consecutive returns to Rust.
ignore = cuts['apply'] | {'now', 'return'}


def segments(sequence, edges):
    # Prefix identity in a trie, with exact equality on each transition.
    state = 0
    begin = {mode: (0, 0) for mode in cuts}
    for i, op in enumerate(sequence):
        tag = op[0]
        if tag in cuts['apply']:
            for mode, markers in cuts.items():
                if tag in markers:
                    start, prefix = begin[mode]
                    boundary = 'child' if tag == 'child' else 'argument'
                    yield mode, prefix, sequence[start:i], boundary
        state = edges.setdefault((state, op), len(edges) + 1)
        for mode, markers in cuts.items():
            if tag in markers:
                begin[mode] = i + 1, state
    for mode, (start, prefix) in begin.items():
        yield mode, prefix, sequence[start:], 'end'


class Paths:
    """A trie on complete segments. Only fork nodes require separate dispatch."""
    def __init__(self):
        self.roots = {}
        self.next = defaultdict(dict)
        self.bodies = Table()
        self.visits = Counter()
        self.index = 0

    def fresh(self):
        self.index += 1
        return self.index

    def publish(self, guard, steps):
        if guard not in self.roots:
            self.roots[guard] = self.fresh()
        node = self.roots[guard]
        for body, marker in steps:
            self.visits[node] += 1
            self.bodies.publish(node, (body,))
            children = self.next[node]
            if (body, marker) not in children:
                children[body, marker] = self.fresh()
            node = children[body, marker]

    def classify(self, guard, steps):
        node = self.roots.get(guard)
        i = 0
        while i < len(steps):
            if node is None:
                yield 'cold', weight(steps[i:]), 0
                return
            children = self.next[node]
            if len(children) > 1:
                # Return to the actual handler at a fork. With different
                # bodies even this part must be delegated to Rust.
                guess = self.bodies.seen[node]
                body, marker = steps[i]
                verdict = 'blocked' if not guess else 'hit' if guess[0] == body else 'wrong'
                yield verdict, weight([steps[i]]), self.visits[node]
                node = children.get((body, marker))
                i += 1
                continue
            # Batch the single-child path known from previous expressions.
            # Any divergence loses the entire remaining prediction.
            start = i
            support = self.visits[node]
            while len(children) == 1:
                if i >= len(steps) or steps[i] not in children:
                    yield 'wrong', weight(steps[start:]), support
                    return
                node = children[steps[i]]
                i += 1
                children = self.next[node]
            assert i > start
            yield 'hit', weight(steps[start:i]), support


def weight(steps):
    return sum(op[0] not in ignore for (body, end), marker in steps for op in body)


def dispatch(guard, seq, edges, table, paths, pending, families=None):
    steps = []
    pos = 0
    for mode, prefix, body, end in segments(seq, edges):
        key = (guard, mode, prefix)
        guess = table.seen.get(key, False)
        observed = (body, end)
        pending.append((table, key, (observed,)))
        if not guess:
            result = 'cold' if guess is False else 'blocked'
        else:
            result = 'hit' if guess[0] == observed else 'wrong'
        yield mode, result, sum(op[0] not in ignore for op in body)
        if mode == 'apply':
            if result == 'hit' and families is not None:
                families[tuple(op[0] for op in body if op[0] not in ignore)] += 1
            pos += len(body)
            steps.append((observed, seq[pos] if end != 'end' else None))
            pos += end != 'end'
    assert pos == len(seq)
    for result, count, support in paths.classify(guard, steps):
        yield 'adaptive', result, count
        # One observed continuation never licenses a prediction here.
        skip = result in ('hit', 'wrong') and support < 2
        yield 'twice', 'blocked' if skip else result, count
    pending.append((paths, guard, steps))


def measure(case, frames, rows, families):
    table = Table()
    edges = {}
    paths = Paths()
    pending = defaultdict(list)
    for f in frames:
        for dest, key, answer in reversed(pending.pop(f.start, ())):
            dest.publish(key, answer)
        if f.tag != 'E' or f.args[2] != 'OperatorChain':
            continue
        sample = expression(f)
        if isinstance(sample, str):
            continue
        guard = keys(f)[-1]
        seq = tuple(sample[0].canonical)
        # Only earlier expressions that had already finished on entry
        # are available. When resuming, condition on the *actual* prefix.
        group = 'large' if case[1] < 3 else 'rest'
        counts = families[case[0], group]
        for mode, result, count in dispatch(guard, seq, edges, table, paths, pending[f.end], counts):
            for size in ('all', group):
                row = rows[case[0], size, mode]
                row['probes'] += 1
                row['ops'] += count
                row[result] += 1
                row[result+'_ops'] += count
                if result == 'hit' and count >= 4:
                    row['long_ops'] += count


def rank(counts, file):
    out = csv.writer(file, lineterminator='\n')
    out.writerow(['pass','size','tags','segments','ops'])
    for k, data in sorted(counts.items()):
        choices = sorted((s for s in data if len(s) >= 4), key=lambda s: (-len(s)*data[s], s))
        for seq in choices[:10]:
            out.writerow([*k, '/'.join(seq), data[seq], len(seq)*data[seq]])
        for name, group in [('remaining', choices[10:]), ('short', [s for s in data if len(s)<4])]:
            out.writerow([*k, name, sum(data[s] for s in group), sum(data[s]*len(s) for s in group)])


if __name__ == '__main__':
    families = defaultdict(Counter)
    rows = defaultdict(Counter)
    with open(sys.argv[1]) as stream:
        for case, frames in checks(stream):
            measure(case, frames, rows, families)
    with open(sys.argv[2], 'w') as file:
        rank(families, file)
    out = csv.writer(sys.stdout, lineterminator='\n')
    cols = 'probes ops cold blocked hit wrong cold_ops blocked_ops hit_ops wrong_ops long_ops'.split()
    out.writerow(['pass','size','mode',*cols])
    for key, c in sorted(rows.items()):
        assert c['ops'] == rows[(*key[:2], 'whole')]['ops']
        for unit, suffix in [('ops', '_ops'), ('probes', '')]:
            assert c[unit] == sum(c[r+suffix] for r in ['cold','blocked','hit','wrong'])
        out.writerow([*key, *(c[k] for k in cols)])

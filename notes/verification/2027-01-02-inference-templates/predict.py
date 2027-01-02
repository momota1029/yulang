"""Simulate an online choice. Only the prefix seen before expression entry is usable."""
from collections import defaultdict
from events import Names, expression


def keys(f):
    _, site, kind, now, arm, marker = f.args
    flags, *children = f.front
    names = Names()
    names.add('input', now, *children)
    shape = kind, tuple(names.canonical)
    owner = f.ancestor('C')
    mode = tuple(owner.args[1:]) if owner else ()
    return [('site',site), ('front', shape),
            ('guard', (shape, flags, arm, marker, mode, tuple(names.facts)))]


class Table:
    # The first conflicting trace bars the key for the remainder of this check.
    def __init__(self):
        self.seen = {}

    def publish(self, key, answer):
        if key in self.seen:
            old = self.seen[key]
            if not old or not answer or old[0] != answer[0]:
                self.seen[key] = None
        else:
            self.seen[key] = answer


def simulate(case, frames, costs, charge, details, examples):
    table = Table()
    pending = defaultdict(list)
    for f in frames:
        for key, answer in reversed(pending.pop(f.start, ())):
            table.publish(key, answer)
        if f.tag != 'E':
            continue
        owner = f.ancestor('C')
        body = owner.args[0] if owner else '-'
        site, kind = f.args[1:3]
        # Freeze predictions before reading the observed path or its result.
        views = keys(f)
        guesses = [table.seen.get(key, False) for key in views]
        observed = expression(f)
        ns = costs[f.start]
        if isinstance(observed, str):
            current, count = None, 0
        else:
            names, tags = observed
            count = len(tags)
            current = (tuple(names.canonical), tuple(names.facts),
                       f.out[1].partition(':')[2], site, body, f.start)
        for (mode, key), guess in zip(views, guesses):
            pending[f.end].append(((mode, key), current))
            def add(name):
                charge((*case,mode,name),ns,count)
            add('visits')
            if not guess:
                add('cold' if guess is False else 'blocked')
                continue
            add('offered')
            if not current or guess[0] != current[0]:
                result = 'wrong'
                if not current:
                    add('wrong_' + observed)
            else:
                result = 'hit'
                if guess[1] == current[1]:
                    add('same_facts')
                if guess[2] != current[2]:
                    add('changed_answer')
                if guess[3] != site:
                    add('other_site')
                if body != '-' and guess[4] not in ('-',body):
                    add('other_body')
                if count >= 4:
                    add('four_plus')
            add(result)
            if mode == 'guard':
                charge((case[0], 'large' if case[1] < 3 else 'rest', kind, result), ns, count, details)
            if result == 'wrong' or (current and guess[2] != current[2]):
                k = mode + ('_wrong' if result == 'wrong' else '_changed')
                examples.setdefault(k, (*case, guess[-1], f.start))

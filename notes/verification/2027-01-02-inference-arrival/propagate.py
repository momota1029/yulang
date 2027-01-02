"""Scalar projections over a recorded graph. No execution of shape or choice rules."""
from collections import defaultdict

# In this probe Int, Rat and Float are bits 0..2. They form a chain.
# Bool, Str, unit and range are independent. -1 is absence of an upper
# requirement, distinct from the union of all the scalar alternatives.
def down(x):
    if x == -1:
        return x
    return x | (3 if x & 4 else 1 if x & 2 else 0)


def canonical(x):
    return x & ~(3 if x & 4 else 1 if x & 2 else 0)


def meet(a,b):
    if a == -1 or b == -1:
        return b if a == -1 else a
    return canonical(down(a) & down(b))


class Frontier:
    """graph/frontier.rs drains the highest bit in the last active word."""

    def __init__(self, seeds):
        self.tags = list(seeds)
        self.index = {tag:i for i,tag in enumerate(self.tags)}
        self.words = [0] * ((len(self.tags)+63)//64)
        self.active = []

    def append(self, tag):
        word, bit = divmod(self.index[tag], 64)
        if self.words[word] == 0:
            self.active.append(word)
        self.words[word] |= 1 << bit

    def pop(self):
        word = self.active[-1]
        bit = self.words[word].bit_length() - 1
        self.words[word] ^= 1 << bit
        if not self.words[word]:
            self.active.pop()
        return self.tags[word*64+bit]

    def __bool__(self):
        return bool(self.active)


def propagate(seeds, edges, upper=True, trace=None, senders=None):
    value = seeds.copy()
    targets = defaultdict(list)
    for a,b in edges:
        if upper:
            targets[b].append(a)
        else:
            targets[a].append(b)
    empty = -1 if upper else 0
    plain = upper and all(x == -1 or x == canonical(x) for x in seeds.values())
    work = Frontier(seeds) if plain else []
    for v,x in seeds.items():
        if x != empty and v in targets and (senders is None or v in senders):
            work.append(v)
    while work:
        i = work.pop()
        x = value[i]
        for j in targets.get(i, ()):
            old = value[j]
            new = meet(old,x) if upper else down(old) | down(x)
            if trace is not None:
                trace.append((j,i,int(new != old),down(x)))
            if new != old:
                value[j] = new
                if j in targets or not plain:
                    work.append(j)
    return value


def checked(component):
    # Replay the bit frontier or raw stack, including duplicate visits and writes.
    u, r = (component.images[k] for k in ('upper','result'))
    assert u.branch == r.branch and u.before == r.before
    visits = []
    result = propagate(u.upper, u.before, trace=visits)
    assert [v[:3] for v in visits] == component.visits, (visits[:8],component.visits[:8])
    assert result == r.upper and u.lower == r.lower
    return u, result, visits


def summary(early, edges, goal, result, verified, upper):
    # Witness intersection uses both snapshots. This retrospective check
    # can never be used as the predicate for starting work early.
    if upper:
        start, later, empty = early.upper, goal.upper, -1
        def survives(x,y):
            return down(y) & down(x) == down(y)
    else:
        start, later, empty = early.lower, goal.lower, 0
        def survives(x,y):
            return down(y) & down(x) == down(x)
    safe = {v:(x if v in later and survives(x,later[v]) else empty) for v,x in start.items()}
    guess = propagate(start, edges, upper)
    audited = propagate(safe, verified, upper)
    assert all(v not in later or survives(x,result[v]) for v,x in audited.items())
    changed = {v for v,x in result.items() if down(x) != down(later[v])}
    early_changes = {v for v,x in guess.items() if down(x) != down(start[v])}
    return audited, dict(
        changed=len(changed),
        matched=sum(v in guess and down(guess[v]) == down(result[v]) for v in changed),
        witnessed=sum(v in audited and down(audited[v]) == down(result[v]) for v in changed),
        predicted=len(early_changes),
        absent=sum(v not in later for v in early_changes),
        incompatible=sum(v in later and not survives(guess[v],result[v]) for v in early_changes),
        unsupported=sum(down(guess[v]) != down(audited[v]) for v in early_changes),
    )


def test():
    assert meet(-1, 0) == 0 and meet(4, 2) == 2 and meet(2, 1) == 1
    assert meet(5, 6) == 4 and meet(4, 8) == 0
    seeds = {1:-1, 2:-1, 3:4, 4:1}
    edges = [(1,2), (2,3), (3,1), (1,4)]
    assert propagate(seeds,edges) == {1:1,2:1,3:1,4:1}
    assert propagate({1:4,2:0,3:0,4:0},edges,False) == dict.fromkeys(seeds,7)
    # A repeated insertion within an active word is idempotent.
    pending = Frontier(dict.fromkeys(range(150),-1))
    for v in [0,70,100,70,129,2,1]:
        pending.append(v)
    assert [pending.pop() for _ in range(6)] == [129,100,70,2,1,0] and not pending
    for x in range(128):
        assert down(canonical(x)) == down(x)
        for y in range(128):
            assert down(meet(x,y)) == down(x) & down(y)


if __name__ == '__main__':
    test()

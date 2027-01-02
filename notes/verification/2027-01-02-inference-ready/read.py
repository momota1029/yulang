"""Decode the order of calls in solve_with. Pointers never leave their live group."""
from collections import Counter
from dataclasses import dataclass, field


@dataclass
class Entry:
    ids: tuple
    status: str = ""
    pre: int = 0
    clean_before: int = 0
    stored: int = 0
    post: int = 0
    clean_after: int = 0
    portable: int = 0
    exported: int = 0
    reads: set = field(default_factory=set)
    misses: set = field(default_factory=set)
    waits: set = field(default_factory=set)
    metrics: Counter = field(default_factory=Counter)


@dataclass
class Wave:
    flags: tuple
    sizes: list
    lexical: list
    edges: list
    known: set
    entries: list = field(default_factory=list)


def cases(path):
    key = wave = entry = None
    expansion = None
    for line in path.open():
        op, *fields = line.split()
        if op == "case":
            assert key is None
            key = tuple(map(int, fields))
            waves, counts = [], Counter()
            expansion = None
        elif op == "done":
            assert key is not None
            yield key, waves, counts
            key = wave = entry = None
        elif key is None:
            continue
        elif op == "expansion":
            expansion = set()
        elif op == "group":
            assert wave is None
            n, *flags = map(int, fields)
            counts["groups"] += 1
            slots, sizes, lexical, edges, tried = {}, [], [], [], set()
            if flags[-1]:
                assert expansion is not None
            else:
                expansion = None
        elif op == "slot":
            i, addr, size, *targets = fields
            assert int(i) == len(slots) and addr not in slots
            slots[addr] = int(i)
            sizes.append(int(size))
            lexical.append(set(map(int, targets)))
            edges.append(lexical[-1].copy())
        elif op == "wave":
            assert len(slots) == n and wave is None
            wave = Wave(tuple(flags), sizes, lexical, [x.copy() for x in edges],
                        set(map(int, fields)))
            waves.append(wave)
        elif op == "entry":
            entry = Entry(tuple(map(int, fields)))
            wave.entries.append(entry)
        elif op == "barrier":
            assert sorted(i for e in wave.entries for i in e.ids) == list(range(n))
            wave = entry = None
        elif op == "closed":
            assert wave is None
        # Root expressions can produce ungrouped body and defer events.
        elif entry is None:
            continue
        elif op in ("held", "head", "known", "restore", "collect"):
            assert not entry.status
            entry.status = op
            if op == "collect":
                counts["retried_here"] += len(tried.intersection(entry.ids))
                if expansion is not None:
                    counts["retried_growth"] += len((expansion - tried).intersection(entry.ids))
                    expansion.update(entry.ids)
                tried.update(entry.ids)
        elif op == "pre":
            entry.pre, entry.clean_before, entry.stored = map(int, fields)
        elif op == "portable":
            entry.portable = int(fields[0])
        elif op == "end":
            entry.exported = int(fields[0])
        elif op == "post":
            entry.post, entry.clean_after, success, missed = map(int, fields)
            assert entry.exported == success + entry.metrics["layout"]
            entry.exported = success
            entry.metrics["missed_slot"] += missed
        elif op == "wait":
            owner, target, new = map(int, fields)
            assert new == (target not in edges[owner]) and owner in entry.ids
            edges[owner].add(target)
            entry.waits.add(target)
            entry.metrics["added"] += new
            entry.metrics["wait"] += 1
        elif op == "read":
            addr, hit = fields
            if addr in slots:
                (entry.reads if int(hit) else entry.misses).add(slots[addr])
                entry.metrics["hits" if int(hit) else "misses"] += 1
            else:
                entry.metrics["other_hit" if int(hit) else "other_miss"] += 1
        elif op == "trial":
            local, replay = map(int, fields)
            entry.metrics["local" if local else "outer"] += 1
            entry.metrics["replay"] += replay
        elif op == "body":
            local, dots, selectors = map(int, fields)
            entry.metrics["dots"] += dots
            entry.metrics["selectors"] += selectors
        elif op == "optional":
            entry.metrics["optional"] += 1
            entry.metrics["stalls"] += int(fields[1])
        elif op in ("outside", "infix", "dot", "layout", "receiver", "inner", "residual"):
            entry.metrics[op] += 1
        else:
            raise ValueError(line)
    assert key is None


def timed(path):
    current = None
    result = {}
    for line in path.open():
        op, *fields = line.split()
        if op == "case":
            current = tuple(map(int, fields))
            assert current not in result
            result[current] = []
        elif op == "done":
            current = None
        elif op == "time":
            assert current is not None
            result[current].append(tuple(map(int, fields)))
        else:
            raise ValueError(line)
    assert current is None
    return result

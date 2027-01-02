"""Read one check at a time. Ownership follows dynamic nesting, not source spans."""
from dataclasses import dataclass, field
import re


@dataclass(slots=True)
class Scope:
    tag: str
    args: list
    start: int
    parent: object
    end: int = -1
    ops: list = field(default_factory=list)
    out: tuple = ()
    front: tuple = ()
    states: dict = field(default_factory=dict)
    decisions: list = field(default_factory=list)
    children: list = field(default_factory=list)

    def ancestor(self, tag):
        p = self.parent
        while p and p.tag != tag:
            p = p.parent
        return p


def checks(lines):
    case = None
    for raw in lines:
        if raw.startswith('CASE '):
            assert case is None
            _, run, p, i = raw.split()
            assert run == '0'
            case = int(p), int(i)
            stack, frames = [], []
        elif case is None:
            continue
        elif raw.startswith('+ '):
            _, tag, *args = raw.split()
            f = Scope(tag, args, len(frames), stack[-1] if stack else None)
            if stack:
                stack[-1].children.append(f.start)
                if stack[-1].tag == 'E':
                    stack[-1].ops.append(f)
            stack.append(f)
            frames.append(f)
        elif raw.startswith('-'):
            stack.pop().end = len(frames)
        elif raw.startswith('FRONT '):
            assert stack[-1].tag == 'E' and not stack[-1].front
            stack[-1].front = tuple(raw.split()[1:])
        elif raw.startswith('OUT '):
            stack[-1].out = tuple(raw.split()[1:])
        elif raw.startswith('OP '):
            assert stack[-1].tag == 'E'
            stack[-1].ops.append(tuple(raw.split()[1:]))
        elif raw.startswith('STATE '):
            _, phase, shape, facts, probing, decision = raw.split()
            assert stack[-1].tag == 'S'
            stack[-1].states[phase] = (shape, facts, probing, decision)
        elif raw.startswith('OMIT '):
            for f in reversed(stack):
                if f.tag == 'S':
                    f.decisions.append(tuple(raw.split()[1:]))
                    break
        elif raw.startswith('DONE'):
            assert not stack
            yield case, frames
            for f in frames:
                f.ops.clear()   # Break cycles before parsing the next check.
            case = None
        else:
            raise ValueError(raw[:150])
    assert case is None


def times(lines):
    result = {}
    for line in lines:
        tag, *args = line.split()
        if tag == 'CASE':
            run, p, i = map(int, args)
            seq = result.setdefault((p, i), [])
            assert run == len(seq)
            events = []
            seq.append(events)
        else:
            stop, ns = map(int, args)
            events.append((tag, stop, ns))
    return result


def exclusive(frames, series):
    assert len(series) == 4
    target = [(f.tag, f.end) for f in frames]
    for r in series:
        assert [(t, e) for t, e, _ in r] == target
    result = []
    for f in frames:
        cost = tuple(r[f.start][2] - sum(r[i][2] for i in f.children) for r in series)
        assert min(cost) >= 0
        result.append(cost)
    for k, r in enumerate(series):
        assert sum(a[k] for a in result) == sum(r[f.start][2] for f in frames if not f.parent)
    return result


# Fresh IDs follow allocation order. External operands follow first use.
# Popped argument rows may be reallocated under the same physical index.
operand = re.compile(r'([prd])([0-9]+)(:.*)?$')


class Names:
    def __init__(self):
        self.map = {}
        self.count = dict.fromkeys('prdPRD', 0)
        self.facts = []
        self.erased = []
        self.canonical = []

    def add(self, tag, *args):
        dst = []
        for i, a in enumerate(args):
            m = operand.fullmatch(a)
            if m is None:
                dst.append(a)
                continue
            k, n, facts = m.groups()
            key = (k, n)
            if i == 0 and tag in ('P', 'R', 'D'):
                assert k.upper() == tag
                if key in self.map:
                    raise ValueError('unseen rollback')
                k = tag
            if key not in self.map:
                self.map[key] = (k, self.count[k])
                self.count[k] += 1
            dst.append(self.map[key])
            if tag != 'return':
                self.facts.append(facts)
            if tag == 'pop':
                del self.map[key]
        self.canonical.append((tag, *dst))
        self.erased.append((tag, *(v[0] if isinstance(v, tuple) else v for v in dst)))


def expression(f):
    branch, site, kind, now, arm, marker = f.args
    exit_branch, result, error = f.out
    if result == '-' or error == '1':
        return 'stop'
    if exit_branch != branch:
        return 'switch'
    names = Names()
    names.add('now', now)
    tags = []
    for item in f.ops:
        if isinstance(item, Scope):
            if item.tag != 'E' or item.out[1] == '-' or item.out[2] != '0':
                return 'nested'
            if item.args[0] != branch or item.out[0] != branch:
                return 'switch'
            # A child is opaque. Its result is an input to the enclosing
            # operations, including a repeated use of an earlier operand.
            names.add('child', item.args[2], item.args[3], item.out[1])
        else:
            other, tag, *args = item
            if other != branch:
                return 'switch'
            try:
                names.add(tag, *args)
            except ValueError:
                return 'rollback'
            tags.append(tag)
    if not tags:
        return 'empty'
    names.add('return', result)
    return names, tags

"""Read the observation build's tape. Ports are identified by their birth."""
from dataclasses import dataclass, field


@dataclass
class Image:
    family: int
    branch: int
    probe: int
    lower: dict
    upper: dict
    flags: dict
    pending: list
    before: list

    @classmethod
    def parse(cls, fields):
        numbers = iter(map(int, fields))
        family, branch, probe, n, m = (next(numbers) for _ in range(5))
        lo, hi, flags = {}, {}, {}
        for i in range(n):
            tag, a, b, f = (next(numbers) for _ in range(4))
            assert tag not in lo
            lo[tag], hi[tag], flags[tag] = a, b-1, f
        pending = [(next(numbers), next(numbers)) for _ in range(m)]
        before = [(a, next(numbers)) for a in numbers]
        for edges in (pending, before):
            assert all(a in lo and b in lo for a,b in edges)
        return cls(family, branch, probe, lo, hi, flags, pending, before)

    def candidates(self):
        # Project only edges with plain endpoints at the observed prefix.
        return list(dict.fromkeys((a,b) for a,b in self.before+self.pending
                                  if not (self.flags[a] or self.flags[b])))


@dataclass
class Component:
    images: dict = field(default_factory=dict)
    flow: list = field(default_factory=list)
    pops: list = field(default_factory=list)
    visits: list = field(default_factory=list)
    foreign: int = 0
    closed: bool = False


def cases(path):
    stack, key, components = [], None, []
    with open(path) as f:
        for line in f:
            op, *args = line.split()
            if op == 'case':
                assert key is None
                key = tuple(map(int,args))
            elif key is None:
                continue  # Prelude initialization
            elif op == 'done':
                assert not stack
                yield key, components
                key, components = None, []
            elif op == 'component':
                c = Component()
                components.append(c)
                stack.append(c)
            elif op == 'end':
                c = stack.pop()
                assert c.closed == ('solve' in c.images)
                assert ('result' in c.images) == ('upper' in c.images)
            else:
                c = stack[-1]
                if op == 'image':
                    name = args[0]
                    assert name not in c.images
                    c.images[name] = Image.parse(args[1:])
                elif op == 'flow':
                    c.flow.append(tuple(map(int,args)))
                elif op == 'pop':
                    c.pops.append(tuple(map(int,args)))
                elif op == 'visit':
                    c.visits.append(tuple(map(int,args)))
                elif op == 'foreign':
                    c.foreign += 1
                elif op == 'solved':
                    c.closed = True
                else:
                    raise ValueError(line[:120])
    assert not stack and key is None

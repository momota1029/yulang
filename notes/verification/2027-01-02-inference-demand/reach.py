"""Projection through a nonrecursive grammar. A reader emits a fixed prefix
then cycles. The length is a separate integer, never a list of that size.

Endpoints ('arg', slot, q) describe a continuation at the caller's actual.
A ('leaf', site) endpoint is final. A missing field always declines.
"""


def put(row, endpoint, lo, hi):
    if endpoint in row:
        a, b = row[endpoint]
        lo, hi = min(a, lo), max(b, hi)
    row[endpoint] = lo, hi


def answer(row, depth):
    if any(e[0] == "miss" or bounds != (depth, depth) for e, bounds in row.items()):
        return None
    return frozenset(e[:2] for e in row)


class Plan:
    def __init__(self):
        self.nodes = []

    def node(self, kind, *args):
        self.nodes.append((kind, *args))
        return len(self.nodes) - 1

    def pair(self, a, b):
        return self.node("product", {0: a, 1: b})

    def compile(self, word, repeat=0):
        assert word and 0 <= repeat < len(word)
        rows = []
        for kind, *args in self.nodes:
            table = []
            for q, key in enumerate(word):
                row = {}
                if kind == "arg":
                    row["arg", args[0], q] = (0, 0)
                elif kind == "leaf":
                    row["leaf", args[0]] = (0, 0)
                elif kind == "product":
                    fields, = args
                    if key not in fields:
                        row["miss", key] = (0, 0)
                    else:
                        r = q + 1 if q + 1 < len(word) else repeat
                        for e, (a, b) in rows[fields[key]][r].items():
                            put(row, e, a + 1, b + 1)
                elif kind == "choice":
                    assert args
                    for child in args:
                        for e, bounds in rows[child][q].items():
                            put(row, e, *bounds)
                elif kind == "call":
                    fn, *actuals = args
                    for e, (a, b) in rows[fn][q].items():
                        if e[0] != "arg":
                            put(row, e, a, b)
                            continue
                        _, index, r = e
                        for leaf, (c, d) in rows[actuals[index]][r].items():
                            put(row, leaf, a + c, b + d)
                else:
                    raise ValueError(kind)
                table.append(row)
            rows.append(table)
        return rows

    def expand(self, i, env):
        """Slow comparison. Products and both branches are explicitly built."""
        kind, *args = self.nodes[i]
        if kind == "arg":
            return env[args[0]]
        if kind == "leaf":
            return ("leaf", args[0])
        if kind == "product":
            return {k: self.expand(j, env) for k, j in args[0].items()}
        if kind == "choice":
            return [self.expand(j, env) for j in args]
        assert kind == "call"
        return self.expand(args[0], [self.expand(j, env) for j in args[1:]])


def explicit(tree, path):
    if isinstance(tree, list):
        answers = [explicit(t, path) for t in tree]
        return None if None in answers else frozenset().union(*answers)
    if not path:
        return None if isinstance(tree, dict) else frozenset([tree])
    if not isinstance(tree, dict) or path[0] not in tree:
        return None
    return explicit(tree[path[0]], path[1:])

"""Two eliminations of intermediate products. Nodes have topological integer IDs.

Term = 0 | 1 (formal) | (left, right) (pair) | (body, x, y) (call)
Path = 0 | 1 (projection) | (first, second) (sequential composition)
Every tuple contains IDs in its own arena, including arguments of a call.
"""
from functools import cache


def inverse(terms, rules):
    """Row q is either impossible (None) or a conjunction of bits i * m + r.
    rules[q] describes a pair by a list of (side, state) or None.
    """
    m = len(rules)
    branch = [None if rule is None else sum(1 << (i * m + r) for i, r in set(rule))
              for rule in rules]

    def substitute(bits, args):
        if bits is None:
            return None
        out = 0
        while bits:
            bit = bits & -bits
            i, r = divmod(bit.bit_length() - 1, m)
            need = tables[args[i]][r]
            if need is None:
                return None
            out |= need
            bits ^= bit
        return out

    tables = []
    for term in terms:
        if isinstance(term, int):
            tables.append([1 << (term * m + q) for q in range(m)])
        else:
            outer = branch if len(term) == 2 else tables[term[0]]
            tables.append([substitute(row, term[-2:]) for row in outer])
    return tables


def selector(terms, paths):
    """A hit identifies the formal for arbitrary input trees. None declines."""
    @cache
    def cut(f, g):
        t, p = terms[f], paths[g]
        if isinstance(t, int):
            return None
        if isinstance(p, int):
            if len(t) == 2:
                selected = terms[t[p]]
                if isinstance(selected, int):
                    return selected
        elif len(t) == 3:
            i = cut(t[0], p[0])
            if i is not None:
                return cut(t[1 + i], p[1])
        return None

    return cut


def expand(terms, f, env):
    """Reference semantics. Only for bounded tests."""
    t = terms[f]
    if isinstance(t, int):
        return env[t]
    args = tuple(expand(terms, a, env) for a in t[-2:])
    return args if len(t) == 2 else expand(terms, t[0], args)


def project(paths, g, tree):
    p = paths[g]
    if isinstance(p, int):
        return tree[p]
    return project(paths, p[1], project(paths, p[0], tree))


def observe(rules, q, tree):
    if isinstance(tree, int):
        return tree == q
    return rules[q] is not None and all(observe(rules, r, tree[i]) for i, r in rules[q])


# For all leaves, require the state obtained by flipping on each right turn.
PARITY = [[(0, 0), (1, 1)], [(0, 1), (1, 0)]]


def tower(n):
    """Return shared definitions and IDs of the last producer and two readers."""
    terms = [0, 1, (0, 1), (1, 0)]
    paths = [0, 1]
    xy, yx, rights, mixed = 2, 3, 1, 0
    for _ in range(n):
        terms.extend([(xy, xy, yx), (xy, yx, xy)])
        paths.extend([(rights, rights), (mixed, rights)])
        xy, yx = len(terms) - 2, len(terms) - 1
        rights, mixed = len(paths) - 2, len(paths) - 1
    return terms, paths, xy, rights, mixed

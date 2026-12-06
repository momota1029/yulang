#!/usr/bin/env python3
"""Independent finite sanity check, not a replacement for the Lean proof.

Exact universe has three distinguishable atoms; atoms 0 and 1 share a
displayed family, atom 2 has a different family. Rows are finite sets.
Enumerate every reflexive/transitive relation on three vertices, every
display tuple and partial fixed assignment. Brute-force exact rows are
accumulated before the ceiling filter computes its independent result.
"""
from itertools import product

def included(a, b):
    return a & b == a

def display(r):
    return int(bool(r & 3)) | (2 if r & 4 else 0)

def relations():
    for off in product((False, True), repeat=6):
        bits = iter(off)
        m = tuple(tuple(i == j or next(bits) for j in range(3)) for i in range(3))
        if all(not (m[i][j] and m[j][k]) or m[i][k]
               for i in range(3) for j in range(3) for k in range(3)):
            yield tuple(tuple(j for j in range(3) if m[i][j]) for i in range(3))

show = [display(r) for r in range(8)]
display_admits = [sum(1 << a for a in range(3) if included(display(1 << a), row))
                  for row in range(4)]
all_fixed = tuple(product(range(-1, 8), repeat=3))
all_exact = tuple(product(range(8), repeat=3))
all_display = tuple(product(range(4), repeat=3))
tested = solutions = graphs = wrong = 0
for adj in relations():
    graphs += 1
    edges = [(i, j) for i, upper in enumerate(adj) for j in upper]
    brute = {}
    for exact in all_exact:
        if not all(included(exact[i], exact[j]) for i, j in edges):
            continue
        visible = tuple(show[x] for x in exact)
        for fixed in product(*[(-1, x) for x in exact]):
            key = (visible, fixed)
            old = brute.get(key, (0, 0, 0))
            brute[key] = tuple(old[i] | exact[i] for i in range(3))
    for visible in all_display:
        visible_flows = all(included(visible[i], visible[j]) for i, j in edges)
        for fixed in all_fixed:
            tested += 1
            ceiling = []
            for i, upper in enumerate(adj):
                mask = display_admits[visible[i]]
                for j in upper:
                    if fixed[j] != -1:
                        mask &= fixed[j]
                ceiling.append(mask)
            valid = (visible_flows and
                     all(fixed[i] < 0 or fixed[i] == ceiling[i] for i in range(3)) and
                     tuple(show[x] for x in ceiling) == visible)
            expected = brute.get((visible, fixed))
            assert valid == (expected is not None), (adj, visible, fixed, ceiling, expected)
            if valid:
                solutions += 1
                assert tuple(ceiling) == expected, (adj, visible, fixed, ceiling, expected)

assert graphs == 29 and tested == 29 * (4**3) * (9**3) and 0 < solutions < tested
print(f"PASS brute-force exact assignment enumeration: {graphs} preorders, {tested} cases, {solutions} feasible")
print("PASS computed greatest rows equal the independent bitwise union of all exact solutions")

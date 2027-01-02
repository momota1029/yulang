"""Small deletion, cut and identity checks independent of the recorded corpus."""
import itertools

import operators
from replay import cut, propagate


def check(old, rows):
    prior, _ = propagate(old, cut(old, {})[0], {})
    after, dirty, _ = cut(rows, old)
    full, _ = propagate(rows, after, {})
    fixed = {i: prior[i][0] for i in rows.keys()-dirty}
    delta, _ = propagate(rows, after, fixed)
    assert full == delta | {i: prior[i] for i in fixed}
    a = operators.solve(old, {})
    held = {i: a[i][0] for i in fixed}
    assert operators.solve(rows, {}) == operators.solve(rows, held) | {i: a[i] for i in fixed}
    return dirty, full


def tiny():
    # Include self edges. Tokens remain stable under adjacency edits.
    for n in range(64):
        yield {i: ((1 << i) if (n >> i) & 1 else 0,
                   tuple(j for j in range(2) if (n >> (2+2*i+j)) & 1), None)
               for i in range(2)}


for old, new in itertools.product(tiny(), repeat=2):
    check(old, new)

cycle = {1: (4, (), None), 2: (0, (1, 3), None), 3: (0, (2,), None)}
# Removing the sole source must clear both members despite their old equal answers.
dirty, full = check(cycle, {2: (0, (3,), None), 3: cycle[3]})
assert dirty == {2, 3} and not any(m for m, _ in full.values())
# A new token in the same storage slot forces reconsideration with the same value.
dirty, full = check(cycle, {4: cycle[1], 2: (0, (4, 3), None), 3: cycle[3]})
assert dirty == {2, 3, 4} and full[3][0] == 4
# Adding a second incoming edge to a cycle preserves the fixed upstream boundary.
dirty, full = check(cycle, cycle | {2: (0, (3, 1, 1), None)})
assert dirty == {2, 3} and full[3][0] == 4
# The virtual division transfer changes when the edge becomes internal to an SCC.
outside = {1: (1, (), None), 2: (0, (), 1)}
inside = outside | {1: (1, (2,), None)}
assert operators.solve(outside, {})[2] == (2, 2)
assert operators.solve(inside, {})[2] == (1, 1)
assert cut(inside, outside)[1] == {1, 2}
assert operators.solve({1: (132, (), None), 2: (512, (1,), None)}, {})[2] == (4, 2)

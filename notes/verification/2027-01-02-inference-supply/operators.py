"""Offline operator evidence at the end of Inputs::collect, before group."""

INT, RAT, FLOAT = 1, 2, 4
LOWER = 127  # Scalar tags, unit and range in the trace encoding.
LIVE, STRUCTURED, ANNOTATED = 128, 256, 512


def solve(rows, fixed):
    """Return dirty token -> (evidence, minimum token of its SCC).

    rows maps each active token to (seed, ordinary predecessors, division).
    fixed contains completed evidence on a predecessor-closed subset.
    """
    answers = {}

    def evidence(i):
        return fixed[i] if i in fixed else answers[i][0]

    for members in _components(rows, fixed):
        root = min(members)
        # A singleton with no external join keeps even a raw union mask.
        total = rows[root][0] & ~ANNOTATED
        for i in members:
            seed, before, division = rows[i]
            if i != root:
                total = _join(total, seed & ~ANNOTATED)
            for j in before:
                if j not in members:
                    source = evidence(j)
                    total = _join(total, source & LOWER if seed & ANNOTATED else source)
            if division is not None and division not in members:
                source = evidence(division)
                # Equality with meet(Float) requires a single numeric atom.
                # Live, structured and noncanonical masks all fail this test.
                if source in (INT, RAT, FLOAT):
                    total = _join(total, source | RAT)
                else:
                    total |= LIVE
        for i in members:
            answers[i] = (total, root)
    return answers


def _join(a, b):
    bits = a | b
    if bits & FLOAT:
        return bits & ~(INT | RAT)
    if bits & RAT:
        return bits & ~INT
    return bits


def _components(rows, fixed):
    """Iterative Kosaraju, suppliers first. Fixed vertices cannot cross the cut."""
    after = {i: [] for i in rows if i not in fixed}
    for i in after:
        _, before, division = rows[i]
        for j in before:
            if j not in fixed:
                after[j].append(i)
        if division is not None and division not in fixed:
            after[division].append(i)

    seen = set()
    order = []
    for root in after:
        if root in seen:
            continue
        seen.add(root)
        stack = [(root, iter(after[root]))]
        while stack:
            i, edges = stack[-1]
            j = next(edges, None)
            if j is None:
                order.append(i)
                stack.pop()
            elif j not in seen:
                seen.add(j)
                stack.append((j, iter(after[j])))

    for root in reversed(order):
        if root not in seen:
            continue
        seen.remove(root)
        members = {root}
        todo = [root]
        while todo:
            _, before, division = rows[todo.pop()]
            for j in before:
                if j in seen:
                    seen.remove(j)
                    members.add(j)
                    todo.append(j)
            if division in seen:
                seen.remove(division)
                members.add(division)
                todo.append(division)
        yield members

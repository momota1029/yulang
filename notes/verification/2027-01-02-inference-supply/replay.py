"""Replay one trace. Compare only consecutive observations in the same lineage and pass."""
from collections import Counter, defaultdict
import csv
import json
import sys

import operators


def predecessors(row):
    _, ordinary, division = row
    return ordinary if division is None else ordinary + (division,)


def decode(kind, payload):
    it = iter(payload)
    n = next(it)
    tags, inputs, assumptions = [], [], {}
    for _ in range(n):
        i, raw, alt, size = next(it), next(it), next(it), next(it)
        tags.append(i)
        assumptions[i] = alt
        inputs.append((raw, [next(it) for _ in range(size)]))
    assert len(set(tags)) == n

    def row(i, flags=0, div=0):
        raw, before = inputs[i]
        return raw | flags, tuple(tags[j] for j in before), tags[div-1] if div else None

    observed = {}
    meta = Counter()
    if kind == 'operator':
        was_open, is_open, visits = next(it), next(it), next(it)
        rows, representative = {}, {}
        for i in it:
            flags, div, result, rep = next(it), next(it), next(it), next(it)
            token = tags[i]
            rows[token] = row(i, flags, div)
            observed[token] = result, rep
            representative[rep] = min(representative.get(rep, token), token)
        observed = {k: (v, representative[r]) for k, (v, r) in observed.items()}
        assert visits == sum(len(predecessors(r)) for r in rows.values())
        assert is_open == (was_open or any(v & operators.LIVE for v, _ in observed.values()))
        meta['open'] = is_open
    else:
        rows = {t: row(i) for i, t in enumerate(tags)}
        if kind == 'finish':
            meta[['rejected', 'ok', 'unresolved'][next(it)]] += 1
        elif kind in ('weak', 'table'):
            for t in tags:
                observed[t] = next(it), None
                if kind == 'table':
                    raw, before, _ = rows[t]
                    least = assumptions[t] - 1 if assumptions[t] else raw
                    # transport.rs, including both exclusions.
                    flags = bool(least & 4) + 2*bool(raw & ~7) + 4*bool(least & 6) + 8*bool(raw & ~3)
                    rows[t] = flags, before, None
        else:
            raise ValueError(kind)
    assert next(it, None) is None
    return rows, assumptions, dict(zip(tags, (r for r, _ in inputs))), observed, meta


def cut(rows, old):
    """Invalidate targets of lost as well as added edges. A cycle never supplies itself."""
    after = defaultdict(list)
    dirty = set()
    for i, r in rows.items():
        if old.get(i) != r:
            dirty.add(i)
        for j in predecessors(r):
            after[j].append(i)
    changed = len(dirty)
    todo = list(dirty)
    while todo:
        for i in after[todo.pop()]:
            if i not in dirty:
                dirty.add(i)
                todo.append(i)
    return after, dirty, changed


def propagate(rows, after, fixed):
    """Bitwise union from scratch inside the cut. Retain duplicate edges."""
    stack = []
    values = {}
    for i, (seed, before, div) in rows.items():
        if i in fixed:
            continue
        assert div is None
        values[i] = 0
        for j in before:
            if j in fixed:
                seed |= fixed[j]
        if seed:
            stack.append((i, seed))
    pops = 0
    while stack:
        i, sent = stack.pop()
        pops += 1
        if sent & ~values[i]:
            values[i] |= sent
            for j in after[i]:
                stack.append((j, values[i]))
    return {k: (v, None) for k, v in values.items()}, pops


def compare(kind, branch, data, previous):
    rows, alt, raw, native, c = data
    c.update(events=1, slots=len(raw), active=len(rows))
    c['edges'] = sum(len(predecessors(r)) for r in rows.values())
    c['leaves'] = sum(not predecessors(r) for r in rows.values())
    if previous is None:
        relation, old, answers = 'first', {}, {}
    else:
        prior, old, old_alt, old_raw, answers = previous
        relation = 'same' if prior == branch else 'fork'
        common = rows.keys() & old.keys()
        c.update(shared=len(common), new=len(rows)-len(common), gone=len(old)-len(common),
                 births=len(rows.keys()-old_raw.keys()), lost=len(old.keys()-raw.keys()))
        for i in common:
            c['lower'] += raw[i] != old_raw[i]
            c['alternative'] += alt[i] != old_alt[i]
            c['seed'] += rows[i][0] != old[i][0]
            c['division'] += rows[i][2] != old[i][2]
            if rows[i][1:] == old[i][1:]:
                continue
            c['incoming'] += 1
            added = Counter(predecessors(rows[i])) - Counter(predecessors(old[i]))
            removed = Counter(predecessors(old[i])) - Counter(predecessors(rows[i]))
            c['added'] += added.total()
            c['removed'] += removed.total()
            c['from_new'] += sum(m for k, m in added.items() if k not in old_raw)
            c['from_lost'] += sum(m for k, m in removed.items() if k not in raw)
    after, dirty, initial = cut(rows, old)
    fixed = {i: answers[i][0] for i in rows if i not in dirty}
    c.update(initial=initial, dirty=len(dirty), clean=len(fixed))
    c['saved_edges'] = sum(len(predecessors(rows[i])) for i in fixed)
    c['boundary'] = sum(j in fixed for i in dirty for j in predecessors(rows[i]))
    if kind == 'operator':
        full = operators.solve(rows, {})
        delta = operators.solve(rows, fixed)
    else:
        full, c['pops'] = propagate(rows, after, {})
        delta, c['delta_pops'] = propagate(rows, after, fixed)
    if kind != 'finish':
        assert full == native, (kind, next((i, rows[i], native[i], full[i])
                                          for i in rows if full[i] != native[i]))
    assert delta.keys() == dirty
    assert {**delta, **{k: answers[k] for k in fixed}} == full
    for i in rows.keys() & old.keys():
        c['changed'] += answers[i][0] != full[i][0]
        c['scc_min'] += answers[i][1] != full[i][1]
    return relation, c, (branch, rows, alt, raw, full)


def read(stream):
    totals = defaultdict(Counter)
    case = None
    cases = []
    history = {}
    for line in stream:
        if line.startswith('CASE '):
            _, phase, index = line.split()
            case = int(phase), int(index)
            cases.append(case)
            history.clear()
        elif case is None:
            continue  # Prelude construction
        elif line.startswith('READ '):
            _, category, count = line.split()
            totals[*case, category, 'read'].update(events=1, active=int(count))
        else:
            prefix, kind, family, branch, probing, payload = line.split(maxsplit=5)
            assert prefix == 'STATE'
            key = kind, family
            relation, c, history[key] = compare(kind, branch, decode(kind, json.loads(payload)),
                                                history.get(key))
            c['probes'] = int(probing)
            totals[*case, kind, relation].update(c)
    assert cases == [(p, i) for p in (1, 2) for i in range(43)]
    return totals


FIELDS = """events probes ok rejected unresolved open slots active leaves edges shared new gone
births lost lower alternative seed incoming division added removed from_new from_lost initial
dirty clean changed scc_min saved_edges boundary pops delta_pops""".split()


def report(totals, detail):
    w = csv.writer(sys.stdout, lineterminator='\n')
    if not detail:
        grouped = defaultdict(Counter)
        for (phase, _, kind, relation), counts in totals.items():
            grouped[phase, kind, relation].update(counts)
        totals = grouped
    w.writerow(['pass'] + (['case'] if detail else []) + ['kind', 'relation', *FIELDS])
    for key, c in sorted(totals.items()):
        assert not c.keys()-set(FIELDS)
        w.writerow([*key, *(c[f] for f in FIELDS)])


if __name__ == '__main__':
    if '--group' in sys.argv:
        groups = {}
        for r in csv.DictReader(sys.stdin):
            key = int(r['pass']), int(r['case']), r['kind'], r['relation']
            assert key not in groups
            groups[key] = Counter({k: int(r[k]) for k in FIELDS})
        report(groups, False)
    else:
        report(read(sys.stdin), True)

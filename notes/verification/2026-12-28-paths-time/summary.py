"""Regenerate comparisons in ms. All runs are consecutive, not independent."""
from collections import defaultdict
import csv
from itertools import product
import json
from pathlib import Path
import random
from statistics import mean, median, quantiles
import sys

from measure import BASE, VERSIONS
from record import read

DIR = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent


def observed():
    times = (BASE / 'stages-times.jsonl').read_text().splitlines()
    return [r for r in map(json.loads, times) if r['task'] == 'paths' and r['trial']]


def pct(a, b):
    return 100 * (median(b) / median(a) - 1)


def span(a):
    return f'{median(a):.3f} ({min(a):.3f}–{max(a):.3f})'


def describe(label, a, b, size=None):
    delta = [y - x for x, y in zip(a, b, strict=True)]
    change = pct(a, b)
    wins = sum(d < 0 for d in delta)
    print(f'{label}  {span(a)} → {span(b)}  {change:+.2f}%  '
          f'paired {median(delta):+.3f} ms  shorter {wins}/{len(delta)}', end='')
    if size:
        # Resample whole consecutive batches/squares, always keeping the pair.
        assert len(a) % size == 0
        groups = range(0, len(a), size)
        rng = random.Random(20261228)
        samples = []
        for _ in range(5000):
            draw = rng.choices(groups, k=len(groups))
            samples.append(pct([x for i in draw for x in a[i:i + size]],
                               [x for i in draw for x in b[i:i + size]]))
        q = quantiles(samples, n=40, method='inclusive')
        print(f'  resampled [{q[0]:+.2f}, {q[-1]:+.2f}]%', end='')
    print()
    return change


def original():
    rows = observed()
    a, b = [[r[k] / 1e6 for r in rows] for k in ['before', 'stages']]
    change = describe('previous', a, b)
    for row, old, new in zip(rows, a, b):
        du, ds = [(row['stages_ru_' + k] - row['before_ru_' + k]) * 1000 for k in ['utime', 'stime']]
        print(f"  {row['trial']} {row['first']} first  Δ ms (compile, process user, system) "
              f"{new-old:+.3f} {du:+.3f} {ds:+.3f}")
    for offset in [0, 1]:
        describe('first ' + rows[offset]['first'], a[offset::2], b[offset::2])
    omitted = [pct(a[:i] + a[i+1:], b[:i] + b[i+1:]) for i in range(len(a))]
    pairs = list(zip(a, b))
    gaps = [abs(median(x) - median(y))
            for x, y in (zip(*(p[::s] for p, s in zip(pairs, signs)))
                         for signs in product([1, -1], repeat=len(a)))]
    gap = abs(median(b) - median(a))
    print(f'omit one [{min(omitted):+.2f}, {max(omitted):+.2f}]%  '
          f'label flips |median gap| ≥ {gap:.3f} ms: {sum(d >= gap for d in gaps)}/{len(gaps)}')
    print(f'mean compile change {mean(b) - mean(a):+.3f} ms')
    for key in ('ru_utime', 'ru_stime'):
        x, y = [mean(r[v + "_" + key] for r in rows) * 1000 for v in ['before', 'stages']]
        print(f'mean process {key} {x:.3f} → {y:.3f} ({y-x:+.3f} ms)')
    return change


def load(name):
    return [r for r in read(DIR, name) if r['trial']]


def repeated(threshold):
    rows = load('repeat')
    for sham in [0, 1]:
        a, b = [[r['compile_ns'] / 1e6 for r in rows if r['sham'] == sham and r['label'] == v]
                for v in VERSIONS]
        describe('sham' if sham else 'real', a, b, 6)
        changes = [pct(a[i:i+6], b[i:i+6]) for i in range(0, len(a), 6)]
        for i, change in enumerate(changes):
            if change >= threshold:
                start = i * 6
                describe(f'  batch {i}', a[start:start+6], b[start:start+6])
        print('  batches', ' '.join(f'{x:+.2f}' for x in changes),
              f'  ≥ {threshold:+.2f}% in {sum(x >= threshold for x in changes)}/{len(changes)}')


def comparisons(name, size):
    rows = load(name)
    groups = defaultdict(list)
    for r in rows:
        groups[r['version'], r['setting']].append(r)
    for group in groups.values():
        assert [r['trial'] for r in group] == list(range(1, 1 + len(group)))

    def compare(label, first, second):
        a, b = [[r['compile_ns'] / 1e6 for r in group] for group in (first, second)]
        describe(label, a, b, size)
        if name in ('holdout', 'tip'):
            describe('  full process', *[[r['wall_ns'] / 1e6 for r in g] for g in [first, second]])
        if name in ('probe', 'arena'):
            def split(group):
                t = mean(r['compile_ns'] for r in group) / 1e6
                u = mean(r['user_us'] for r in group) / 1e3
                s = mean(r['system_us'] for r in group) / 1e3
                return [t, u, s, t - u - s]

            old, new = split(first), split(second)
            print('  mean Δ ms (wall, user, system, remainder)',
                  *(f'{y-x:+.3f}' for x, y in zip(old, new)))

    settings = sorted({k[1] for k in groups})
    versions = ['tip'] if name == 'tip' else VERSIONS
    if len(versions) == 2:
        for s in settings:
            a, b = [groups[v, s] for v in versions]
            compare(name + ' ' + s, a, b)
            if name in ('probe', 'arena'):
                for k, divisor in [('compile_ns', 1e6), ('user_us', 1e3), ('system_us', 1e3)]:
                    diffs = [abs(x[k] - y[k]) / divisor for x, y in zip(a, b)]
                    print(f'  |paired Δ| {k} (ms) {span(diffs)}')
    for v in versions:
        for s in settings:
            if s != 'default':
                label = name if name == v else name + ' ' + v
                compare(label + ' default → ' + s, groups[v, 'default'], groups[v, s])
    if name in ('probe', 'arena'):
        for key, group in groups.items():
            print(*key)
            for field, scale in [('user_us', 1e3), ('system_us', 1e3), ('minflt', 1), ('majflt', 1),
                                 ('huge1_kib', 1024), ('vm_compact', 1), ('vm_fallback', 1)]:
                values = [r[field] / scale for r in group]
                print(f'  {field}  {span(values)}  mean {mean(values):.3f}')
            rem = [(r['compile_ns'] - r['cpu_ns']) / 1e6 for r in group]
            print(f'  wall − CPU (ms) {span(rem)}')
            if name == 'arena':
                delta = [(r['arena1_kib'] - r['arena0_kib']) / 1024 for r in group]
                huge = [(r['huge1_kib'] - r['huge0_kib']) / 1024 for r in group]
                print('  resident Δ MiB', span(delta), '  first blocks', span([r['first_blocks'] for r in group]))
                print('  AnonHugePages Δ MiB', span(huge), '  change µs', span([r['switch_ns']/1e3 for r in group]))
        for k in ['advice_count', 'advice_ns', 'discard_kib', 'swap_kib', 'wait_ns']:
            print(k, span([r[k] for r in rows]))
        for s in settings:
            part = [r for r in rows if r['setting'] == s]
            print(s, 'discard', sum(bool(r['discard_kib']) for r in part), '/', len(part),
                  'sibling busy %', span([100*r['cpu9_busy']/r['cpu9_total'] for r in part]))
            print(s, 'THP disable / hints (KiB) at entry and exit',
                  sorted({(r['thp_disabled'], r['hint0_kib'], r['hint1_kib'])
                          for r in rows if r['setting'] == s}))


def arena_diagnostics():
    rows = load('arena')
    off = {(r['trial'], r['version']): r for r in rows if r['arena_changed']}
    for changed in (0, 1):
        group = [r for r in rows if r['arena_changed'] == changed]
        matches = [r for r in group if r['vm_fallback'] + r['vm_alloc'] == r['first_blocks'] * (1 - changed)
                   and r['vm_alloc'] * 2048 == r['huge1_kib'] - r['huge0_kib']]
        print('arena_changed', changed, 'global counters compatible', len(matches), '/', len(group))

    # Descriptive split by observed allocation outcome. These are not randomized strata.
    for full in (False, True):
        a = [r for r in rows if not r['arena_changed']
             and ((r['huge1_kib'] - r['huge0_kib'] == 2048 * r['first_blocks']) == full)]
        if not a:
            continue
        b = [off[r['trial'], r['version']] for r in a]
        print('full coverage', full, 'seq', min(r['seq'] for r in a), max(r['seq'] for r in a))
        for k, d in [('compile_ns', 1e6), ('system_us', 1e3), ('user_us', 1e3),
                     ('minflt', 1), ('vm_fallback', 1), ('vm_compact', 1)]:
            x, y = [[r[k] / d for r in group] for group in [a, b]]
            delta = [new - old for old, new in zip(x, y)]
            print(f'  {k} {span(x)} → {span(y)}  paired {median(delta):+.3f}  '
                  f'lower {sum(t < 0 for t in delta)}/{len(a)}')


def faults(name):
    print(name)
    with (DIR / (name + '.csv')).open() as f:
        runs = [{k: int(v) for k, v in r.items()} for r in csv.DictReader(f)]
    assert [(r['trial'], r['huge']) for r in runs] == [
        (i, flag) for i in range(25) for flag in (i % 2, 1 - i % 2)]
    costs = []
    for flag in [1, 0]:
        rows = [r for r in runs if r['huge'] == flag and r['trial']]
        full = sum(r['full'] for r in rows)
        singles = 32 * len(rows) - full
        first = [(r['full_ns'] + r['single_ns']) / 1e6 for r in rows]
        rest = [r['rest_ns'] / 1e6 for r in rows]
        costs.append([x + y for x, y in zip(first, rest)])
        print(f'huge={flag} full {full}, single {singles}, '
              f'first CPU (ms) {span(first)}, rest {span(rest)}')
        print('  first system', span([r['first_sys_us']/1e3 for r in rows]),
              '  minflt at first', span([r['first_min'] for r in rows]),
              '  major', sum(r['major'] for r in rows))
        print('  remaining minflt − expected',
              span([r['rest_min'] - 511 * (32 - r['full']) for r in rows]))
        for k, count in [('single_ns', singles), ('full_ns', full)]:
            if count:
                print(f'  {k} mean per block {sum(r[k] for r in rows) / count / 1e3:.3f} µs')
    describe('write CPU, MADV_HUGEPAGE → MADV_NOHUGEPAGE', *costs)


if __name__ == '__main__':
    for name in ['pilot', 'check_arena']:
        read(DIR, name)
    repeated(original())
    comparisons('probe', 6)
    comparisons('holdout', 4)
    comparisons('arena', 4)
    arena_diagnostics()
    faults('faults')
    faults('faults-late')
    comparisons('tip', 2)

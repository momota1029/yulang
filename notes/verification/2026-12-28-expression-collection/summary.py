"""Summarize the retained samples or a fresh output directory from measure.sh."""
import csv
import json
from pathlib import Path
from statistics import median
import sys

root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).parent


def json_rows(name, task):
    rows = map(json.loads, (root / name).read_text().splitlines())
    return [r for r in rows if r['task'] == task]


def report(label, pairs, n):
    assert len(pairs) == n
    before, after = zip(*pairs)
    deltas = [b - a for a, b in pairs]
    print(label, end='  ')
    for xs in [before, after]:
        print(f'{median(xs):.3f} [{min(xs):.3f}, {max(xs):.3f}]', end='  ')
    ratio = f'{100 * (median(after) / median(before) - 1):+.2f}%' if median(before) else 'n/a'
    print(f'{ratio}  {median(deltas):+.3f}  {sum(d < 0 for d in deltas)}/{n}')


def in_process(name, task, variant, n):
    with (root / name).open() as f:
        rows = [r for r in csv.DictReader(f) if r['task'] == task]
    lookup = {(int(r['trial']), r['version']): r for r in rows}
    assert len(lookup) == len(rows) == 2 * (n + 1)
    assert len({r['words'] for r in rows}) == 1
    measured = [r for r in rows if int(r['trial'])]
    if 'expr_calls' in rows[0]:
        assert len({r['expr_calls'] for r in measured}) == 1
    if 'literals' in rows[0]:
        assert len({r['literals'] for r in rows}) == 1
    for key in ('expr_ns', 'compile_ns', 'user_us', 'system_us'):
        if key not in rows[0]:
            continue
        divisor = 1e6 if key.endswith('_ns') else 1e3
        pairs = [(int(lookup[i, 'before'][key]) / divisor, int(lookup[i, variant][key]) / divisor)
                 for i in range(1, n + 1)]
        report(f'{name} {key}', pairs, n)


for task in ('paths', 'graphics'):
    print(task)
    profiles = json_rows('profile.jsonl', task)
    assert [p['version'] for p in profiles] == ['before', 'after', 'emit', 'stages']
    for field in ('expr_calls', 'control_words', 'image_sha256', 'pdf_sha256', 'html_sha256'):
        assert len({p[field] for p in profiles}) == 1
    for field in ('local_structure_calls', 'stage_ir', 'expr_ir', 'solve_ir', 'compile_ir',
                  'total_ir', 'allocs', 'reallocs', 'requested_bytes', 'peak_growth', 'retained_growth'):
        xs = [p[field] for p in profiles]
        print(field, *xs, f'{100 * (xs[-1] / xs[0] - 1):+.2f}%')
    print('median [range] in ms, change of medians, median paired delta, faster pairs')
    for name, variant in [('times.jsonl', 'after'), ('stages-times.jsonl', 'stages')]:
        rows = json_rows(name, task)
        assert [r['trial'] for r in rows] == list(range(7))
        report(name, [(r['before'] / 1e6, r[variant] / 1e6) for r in rows[1:]], 6)
    for name in ('paired.csv', 'paired-no-thp.csv'):
        in_process(name, task, 'after', 6)
    in_process('combined.csv', task, 'stages', 24)
    in_process('combined-retain.csv', task, 'stages', 24)

for name in ('combined.csv', 'combined-retain.csv'):
    with (root / name).open() as f:
        rows = [r for r in csv.DictReader(f) if int(r['trial'])]
    print(name, 'both tasks and versions, excluding warm-up')
    for key in ('minflt', 'majflt', 'system_us'):
        xs = [int(r[key]) for r in rows]
        print(key, median(xs), f'[{min(xs)}, {max(xs)}]')

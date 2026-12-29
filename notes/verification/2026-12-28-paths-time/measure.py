"""Run fresh Linux math_pdf processes, validating every PDF against the archived digest."""
import hashlib
import json
import os
from pathlib import Path
import random
import resource
import subprocess
import sys
import tempfile
import time

BASE = Path(__file__).resolve().parent.parent / '2026-12-28-expression-collection'
REFERENCE = next(row['pdf_sha256'] for row in map(json.loads, (BASE / 'profile.jsonl').read_text().splitlines())
                 if row['task'] == 'paths' and row['version'] == 'before')
# 0d30510b7b changed the PDF writer. Check that version against its own output.
TIP_REFERENCE = '304355355d7b7f9387ce0964b6c32237b6dfbf54d85c1066b079331dc5c5e1e2'
VERSIONS = ['before', 'after']
DEFAULT = 'default'
OPTIONS = {DEFAULT: {}, 'no_thp': {'MIMALLOC_ALLOW_THP': '0'},
           'retain': {'MIMALLOC_PURGE_DELAY': '-1'},
           'arena_off': {'PATHS_DENY_ARENA_THP': '1'}}
RUSAGE = ['ru_utime', 'ru_stime', 'ru_minflt', 'ru_majflt', 'ru_nvcsw', 'ru_nivcsw']
COUNTERS = ['compact_stall', 'compact_success', 'thp_fault_alloc', 'thp_fault_fallback',
            'pgscan_direct', 'pswpin', 'pswpout']


def vm(sibling):
    values = dict(line.split() for line in Path('/proc/vmstat').read_text().splitlines())
    snapshot = {k: int(values[k]) for k in COUNTERS}
    if sibling:
        # Busy ticks on the sibling of CPU 8 on this host, including processes
        # outside our run. Ignore guest ticks already included in user/nice.
        line = next(s for s in Path('/proc/stat').read_text().splitlines() if s.startswith('cpu9 '))
        ticks = list(map(int, line.split()[1:9]))
        snapshot.update(cpu9_total=sum(ticks), cpu9_busy=sum(ticks) - ticks[3] - ticks[4])
    return snapshot


def schedule(experiment):
    rng = random.Random(20261228)
    if experiment == 'pilot':
        for kind, options in [('pdf', [DEFAULT]), ('probe', [DEFAULT, 'no_thp', 'retain'])]:
            for setting in options:
                for v in VERSIONS:
                    yield dict(kind=kind, version=v, setting=setting, trial=0)
    elif experiment == 'repeat':
        for v in VERSIONS[::-1]:
            yield dict(kind='pdf', version=v, setting=DEFAULT, trial=0)
        # Replay the six pairs with real versions and with identical binaries
        # under the same labels. Balance which of the two comes first.
        orders = [0, 1] * 5
        rng.shuffle(orders)
        for batch, start in enumerate(orders):
            for fake in (start, 1 - start):
                for trial in range(1, 7):
                    order = VERSIONS if trial % 2 else VERSIONS[::-1]
                    for label in order:
                        v = VERSIONS[batch % 2] if fake else label
                        yield dict(kind='pdf', batch=batch, sham=fake, label=label,
                                   trial=trial, version=v, setting=DEFAULT)
    else:
        # Balanced orders. Across each square every condition occupies each
        # position once and every distinct ordered pair is adjacent once.
        kind, settings, squares = {
            'probe': ('probe', [DEFAULT, 'no_thp', 'retain'], 6),
            'holdout': ('pdf', [DEFAULT, 'no_thp'], 8),
            'check_arena': ('arena', [DEFAULT, 'arena_off'], 0),
            'arena': ('arena', [DEFAULT, 'arena_off'], 8),
            'tip': ('pdf', [DEFAULT, 'no_thp'], 10),
        }[experiment]
        versions = ['tip'] if experiment == 'tip' else VERSIONS
        cells = [(v, s) for s in settings for v in versions]
        for v, setting in cells:
            yield dict(kind=kind, version=v, setting=setting, trial=0)
        n = len(cells)
        order = [0] + [(k + 1) // 2 if k % 2 else n - k // 2 for k in range(1, n)]
        for square in range(squares):
            rng.shuffle(cells)
            for row, offset in enumerate(rng.sample(range(n), n)):
                for index in order:
                    v, setting = cells[(offset + index) % n]
                    yield dict(kind=kind, version=v, setting=setting, trial=1 + square * n + row)


def measure(root, dest, row, sibling):
    env = os.environ.copy()
    for options in OPTIONS.values():
        for k in options:
            env.pop(k, None)
    env.update(OPTIONS[row['setting']])
    dest.unlink(missing_ok=True)
    exe = root / f"{row['version']}-{row['kind']}"
    cmd = [exe, '--timings', '--flow', 'examples/yumark_paths/main.yu', dest]
    source = 'tip' if row['version'] == 'tip' else 'before'
    counters = vm(sibling)
    ru = resource.getrusage(resource.RUSAGE_CHILDREN)
    start = time.monotonic_ns()
    p = subprocess.run(cmd, cwd=root / source, env=env, capture_output=True, timeout=20)
    wall = time.monotonic_ns() - start
    end = resource.getrusage(resource.RUSAGE_CHILDREN)
    final = vm(sibling)
    if p.returncode:
        raise RuntimeError(p.stderr.decode())
    digest = hashlib.sha256(dest.read_bytes()).hexdigest()
    expected = TIP_REFERENCE if source == 'tip' else REFERENCE
    if digest != expected:
        raise ValueError(f'Unexpected PDF digest {digest}, expected {expected}')
    lines = p.stderr.decode().splitlines()
    [timing] = [line.split(' ', 1)[1] for line in lines if line.startswith('timings_ns ')]
    stages = dict(json.loads(timing))
    row.update(wall_ns=wall, compile_ns=stages['compile'], prelude_ns=stages['prelude'],
               execute_ns=stages['execute'])
    for name in RUSAGE:
        diff = getattr(end, name) - getattr(ru, name)
        if name.endswith('time'):
            diff = round(diff * 1e6)
        row[name] = diff
    for k in counters:
        row[k] = final[k] - counters[k]
    if row['kind'] != 'pdf':
        [record] = [line for line in lines if line.startswith('paths_probe ')]
        fields = dict(pair.split('=') for pair in record.split()[1:])
        row.update({k: int(v) for k, v in fields.items()})
        assert row['core0'] == row['core1'] == 8
        if row['kind'] == 'arena':
            assert row['arena_changed'] == (row['setting'] == 'arena_off')
            assert row['thp_disabled'] == 0 and row['hint0_kib'] == 1048576
    return row


if __name__ == '__main__':
    directory = Path(sys.argv[1]).resolve()
    assert os.sched_getaffinity(0) == {8}
    assert os.environ['YULANG_CACHE'] == 'off'
    assert os.environ['YUMARK_FONTS']
    assert not any(k.startswith('MIMALLOC_') and k not in ('MIMALLOC_ALLOW_THP', 'MIMALLOC_PURGE_DELAY')
                   for k in os.environ)
    with tempfile.TemporaryDirectory(dir=directory) as out:
        dest = Path(out) / 'one.pdf'
        experiment = sys.argv[2]
        sibling = experiment not in ('pilot', 'repeat')
        for number, sample in enumerate(schedule(experiment), 1):
            print(json.dumps(dict(seq=number, **measure(directory, dest, sample, sibling))), flush=True)

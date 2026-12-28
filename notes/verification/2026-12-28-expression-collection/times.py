"""Time the compiler inside math_pdf, comparing every finished PDF."""
import json
from pathlib import Path
import resource
import subprocess
import sys

w = Path(sys.argv[1])
for task in ('paths', 'graphics'):
    ref = (w / f'{task}-before.pdf').read_bytes()
    for i in range(7):
        order = ('before', 'stages') if i % 2 else ('stages', 'before')
        row = dict(task=task, trial=i, first=order[0])
        for version in order:
            dest = w / 'test.pdf'
            start = resource.getrusage(resource.RUSAGE_CHILDREN)
            proc = subprocess.run([w / f'{version}-pdf', '--timings', '--flow',
                                   f'examples/yumark_{task}/main.yu', dest],
                                  cwd=w / 'before', capture_output=True, text=True,
                                  timeout=30, check=True)
            end = resource.getrusage(resource.RUSAGE_CHILDREN)
            # CPU counters cover the whole process including PDF generation.
            for attr in ('ru_utime', 'ru_stime', 'ru_minflt', 'ru_majflt', 'ru_nivcsw'):
                row[f'{version}_{attr}'] = getattr(end, attr) - getattr(start, attr)
            assert ref == dest.read_bytes()
            [timing] = [s.removeprefix('timings_ns ') for s in proc.stderr.splitlines()
                        if s.startswith('timings_ns ')]
            row[version] = dict(json.loads(timing))['compile']
        print(json.dumps(row), flush=True)

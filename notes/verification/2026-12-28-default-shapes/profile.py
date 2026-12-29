"""Collect inclusive Ir counts, allocation counters and output digests."""
import hashlib
import json
from pathlib import Path
import re
import sys


def profile(root, task, version):
    prefix = root / f'{task}-{version}'
    report = prefix.with_suffix('.cg-text').read_text().splitlines()

    def inclusive(symbol):
        [value] = [line.split()[0] for line in report if symbol + ' [' in line]
        return int(value.replace(',', ''))

    raw = prefix.with_suffix('.cg').read_text()
    keys, values = prefix.with_suffix('.alloc').read_text().splitlines()
    result = dict(task=task, version=version,
                  defaults_ir=inclusive('Graph>::solve_defaults'),
                  body_ir=inclusive('source::handler::solve_body'),
                  solve_ir=inclusive('script::Driver>::solve_with'),
                  compile_ir=inclusive('prelude::Prelude>::compile_body'),
                  total_ir=int(re.search(r'^totals: (\d+)', raw, re.M)[1]),
                  **dict(zip(keys.split(), map(int, values.split()), strict=True)))
    for ext in ('image', 'pdf', 'html'):
        data = prefix.with_suffix('.' + ext).read_bytes()
        result[ext + '_sha256'] = hashlib.sha256(data).hexdigest()
    return result


for task in ('paths', 'graphics'):
    for version in ('before', 'after'):
        print(json.dumps(profile(Path(sys.argv[1]), task, version)))

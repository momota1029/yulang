"""Collect inclusive Ir, graph size, and allocation counters from separate builds."""
import hashlib
import json
from pathlib import Path
import re
import sys


def profile(w, task, version):
    prefix = w / f'{task}-{version}'
    report = prefix.with_suffix('.cg-text').read_text().splitlines()

    def inclusive(symbol):
        [value] = [line.split()[0] for line in report if symbol + ' [' in line]
        return int(value.replace(',', ''))

    trace = prefix.with_suffix('.image-log').read_text()
    [graph] = re.findall(r'^bodies (\d+) cells (\d+) pending (\d+)$', trace, re.M)
    header, values = prefix.with_suffix('.alloc').read_text().splitlines()
    raw = prefix.with_suffix('.cg').read_text()
    image = prefix.with_suffix('.image').read_bytes()
    return dict(task=task, version=version,
                prepare_ir=inclusive('branch::Program>::prepare_slots'),
                link_ir=inclusive('branch::compile::Solved>::link'),
                compile_ir=inclusive('prelude::Prelude>::compile_body'),
                total_ir=int(re.search(r'^totals: (\d+)', raw, re.M)[1]),
                **dict(zip(('bodies', 'cells', 'pending'), map(int, graph), strict=True)),
                **dict(zip(header.split(), map(int, values.split()), strict=True)),
                image_bytes=len(image), image_sha256=hashlib.sha256(image).hexdigest())


for task in ('paths', 'graphics'):
    for version in ('before', 'after'):
        print(json.dumps(profile(Path(sys.argv[1]), task, version)))

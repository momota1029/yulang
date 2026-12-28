"""Read a Callgrind Ir profile, allocation counters and output digests."""
import hashlib
import json
from pathlib import Path
import re
import sys


def calls(raw):
    # Count only the entry from solve_component, avoiding double-counting
    # recursive subexpressions. Callgrind compresses the names by number.
    names = dict(re.findall(r'^c?fn=\((\d+)\) (.+)', raw, re.M))
    entries = instructions = lookups = 0
    caller = callee = ''
    lines = iter(raw.splitlines())
    for line in lines:
        if line.startswith('fn=('):
            caller = names[line[4:].split(')')[0]]
        elif line.startswith('cfn=('):
            callee = names[line[5:].split(')')[0]]
        elif line.startswith('calls='):
            count = int(line.split('=')[1].split()[0])
            if caller.endswith('source::solve_component') and callee.endswith('Source>::expr'):
                entries += count
                instructions += int(next(lines).split()[1])
            if re.search(r"modules::Link>::local_structure(?:'\d+)?$", callee):
                lookups += count
    assert entries and instructions and lookups
    return dict(expr_calls=entries, expr_ir=instructions, local_structure_calls=lookups)


def profile(root, task, version):
    prefix = root / f'{task}-{version}'
    report = prefix.with_suffix('.cg-text').read_text().splitlines()

    def inclusive(symbol):
        [value] = [line.split()[0] for line in report if symbol + ' [' in line]
        return int(value.replace(',', ''))

    raw = prefix.with_suffix('.cg').read_text()
    keys, values = prefix.with_suffix('.alloc').read_text().splitlines()
    result = dict(task=task, version=version, **calls(raw),
                  stage_ir=inclusive('Graph>::stage'),
                  solve_ir=inclusive('script::Driver>::solve_with'),
                  compile_ir=inclusive('prelude::Prelude>::compile_body'),
                  total_ir=int(re.search(r'^totals: (\d+)', raw, re.M)[1]),
                  **dict(zip(keys.split(), map(int, values.split()), strict=True)))
    for ext in ('image', 'pdf', 'html'):
        data = prefix.with_suffix('.' + ext).read_bytes()
        result[ext + '_sha256'] = hashlib.sha256(data).hexdigest()
    return result


for task in ('paths', 'graphics'):
    for version in sys.argv[2:]:
        print(json.dumps(profile(Path(sys.argv[1]), task, version)))

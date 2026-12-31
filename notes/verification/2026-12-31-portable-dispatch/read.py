"""Read inclusive counts for two functions and indirect jumps in the portable loop."""
from collections import Counter
from pathlib import Path
import re
import sys


def totals(path, jumps):
    current = ''
    runs = Counter()
    direct = Counter()
    callee = False
    with path.open() as f:
        for line in f:
            if line.startswith('fn='):
                current = ('prepare' if line.strip().endswith('::machine::ssa::portable::prepare') else
                           'run' if '::Program>::run_with_args' in line else
                           'portable' if line.strip().endswith('::machine::ssa::portable::run') else '')
                callee = False
            if current and line.startswith('calls='):
                callee = True
            if current and line.startswith('0x'):
                address, _, n = line.split()
                runs[current] += int(n)
                if current == 'portable' and not callee and int(address, 16) in jumps:
                    direct[int(address, 16)] += int(n)
                callee = False
    assert runs['run'] > 0
    return runs['run'], runs['portable'], sum(direct.values()), runs['prepare']


first = sys.argv[1] == '--first'
if first:
    del sys.argv[1]
log = sys.argv[1]
assembly = Path(log + '.asm').read_text()
# LLVM can duplicate the dispatch tail. Count each jump preceded by
# the load of Code's tag after the destination slot in this x86-64 build.
# Other tables dispatch the column kind or a real operator.
lines = assembly.splitlines()
jumps = set()
for i, line in enumerate(lines):
    m = re.fullmatch(r'\s*([0-9a-f]+):\s+jmp\s+r\w+\s*', line)
    if m and any(re.search(r'movzx .*BYTE PTR \[.*\+0x2\]', x)
                 for x in lines[max(0, i-11):i]):
        jumps.add(int(m[1], 16))
print('dispatch sites:', *(hex(x) for x in sorted(jumps)), file=sys.stderr)
assert jumps
print('case', 'run', 'portable', 'dispatch', *(['prepare'] if first else []), sep='\t')
for i, path in enumerate(sys.argv[2:], 1):
    report = Path(f'{log}.ir.{17*i - (16 if first else 0)}')
    counts = totals(report, jumps)
    print(Path(path).stem, *(counts if first else counts[:3]), sep='\t')

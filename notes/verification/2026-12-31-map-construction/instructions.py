"""Include callees and both fresh VMs, excluding startup and compilation."""
from pathlib import Path
import re
import sys

folder = Path(sys.argv[1])
events = (
    ('execute', 'machine::execute::<false>'),
    ('map', 'machine::Machine<false>>::traverse_numeric::<true>'),
    ('tree_fold', 'machine::Machine<false>>::tree_fold'),
    ('evaluate', 'machine::ordered::lower::evaluate'),
    ('finish', 'machine::ordered::fold::builder::Builder>::finish'),
    ('balance', 'machine::ordered::fold::builder::Builder>::balance'),
    ('consume', 'machine::Machine<false>>::consume'),
    ('returned', 'machine::Machine<false>>::returned'),
)
print('version', 'case', *(name for name, _ in events), sep='\t')
for version in sys.argv[2:]:
    for case in ('entries', 'literal', 'setup', 'digest', 'strings'):
        path = folder / f'{version}-{case}.ir'
        rows = [line for line in path.read_text().splitlines() if re.search(r'\)\s+\*\s+', line)]
        values = []
        for _, symbol in events:
            matches = [int(line.split()[0].replace(',', '')) for line in rows if symbol+' ' in line]
            assert len(matches) <= 1, (symbol, matches)
            values.append(matches[0] if matches else '-')
        assert values[0] != '-'
        print(version, case, *values, sep='\t')

"""Include callees and both fresh VMs, excluding startup and compilation."""
from pathlib import Path
import re
import sys

folder = Path(sys.argv[1])
events = (
    ('execute', 'machine::execute::<false>'),
    ('call', 'machine::Machine<false>>::call'),
    ('enter', 'machine::Machine<false>>::enter'),
    ('walk', 'machine::Machine<false>>::walk'),
    ('ordered_fold', 'machine::Machine<false>>::ordered_fold'),
    ('tree_fold', 'machine::Machine<false>>::tree_fold'),
    ('base_case', 'machine::rebuild::base'),
    ('template', 'machine::walk::Template>::run'),
    ('input', 'machine::walk::Cell>::input'),
    ('discard', 'machine::walk::discard'),
    ('apply', 'machine::rebuild::Change>::apply'),
    ('map', 'machine::Machine<false>>::traverse_numeric::<true>'),
    ('lines', 'machine::Machine<false>>::fold_lines'),
)
print('version', 'case', *(name for name, _ in events), 'collect', sep='\t')
for version in sys.argv[2:]:
    cases = ('log', 'knapsack') if folder.name == 'checks' else ('bst', 'build', 'replace', 'words4096')
    for case in cases:
        if version == 'prior' and case not in ('bst', 'build'):
            continue
        path = folder / f'{version}-{case}.ir'
        rows = [line for line in path.read_text().splitlines() if re.search(r'\)\s+\*\s+', line)]
        values = []
        for _, symbol in events:
            matches = [int(line.split()[0].replace(',', '')) for line in rows if symbol+' ' in line]
            assert len(matches) <= 1, (symbol, matches)
            values.append(matches[0] if matches else '-')
        collection = [int(line.split()[0].replace(',', '')) for line in rows
                      if 'machine::rebuild::base::{closure#0}' in line and
                      ':core::iter::adapters::try_process::' in line]
        assert len(collection) <= 1
        values.append(collection[0] if collection else '-')
        assert values[0] != '-'
        print(version, case, *values, sep='\t')

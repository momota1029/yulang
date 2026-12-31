"""Extract inclusive event counts for the log input from Callgrind's report."""
from pathlib import Path
import re
import sys

d = Path(sys.argv[1])
patterns = {
    'registers': '::Program>::run_with_args::',
    'evaluate': '::lines::Plan>::evaluate ',
    'split': '::lines::Plan>::evaluate::{closure#0}',
}

print("version", "symbol", "Ir", "Dr", "Dw", "I1mr", "D1mr", "D1mw", "ILmr", "DLmr",
      "DLmw", "Bc", "Bcm", "Bi", "Bim", sep='\t')
for v in ('base', 'jit'):
    result = (d / f'{v}.out').read_text().splitlines()
    assert len(result) == 5 and all(r.endswith('\t52795') for r in result[2:4])
    data = (d / f'{v}.ir').read_text()
    assert 'JITBuilder' not in data and '::finalize_definitions' not in data
    for key, name in patterns.items():
        entries = [line for line in data.splitlines() if ' *  ' in line and name in line]
        assert len(entries) == 1, entries
        events = re.sub(r'\(\s*[0-9.]+%\)', '', entries[0].split(' *  ')[0])
        counts = events.replace(',', '').split()
        assert len(counts) == 13
        print(v, key, *counts, sep='\t')

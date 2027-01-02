"""Extract inclusive Ir once per named entry, excluding recursive subentries."""
import csv
from pathlib import Path
import re
import sys

root = Path(sys.argv[1])
syntax = "yu_core::effect::nominal::syntax::"
graph = syntax + "script::rows::graph::"
functions = {
    'total': 'PROGRAM TOTALS',
    'check_at': f'<{syntax}prelude::Prelude>::check_at',
    'model': f'<{graph}envelope::Envelope>::build',
}
for fn in ['solve_from','solve_defaults','solve_cut_from','align_with_cut','expand_shapes','finish_values_from']:
    functions[fn] = f'<{graph}Graph>::{fn}'


def extract(side):
    counts = {}
    for line in (root/f'{side}.ir').read_text().splitlines():
        m = re.fullmatch(r'\s*([0-9,]+)\s+(?:\?\?\?:)?(.*?)(?: \[.*\])?\s*',line)
        if m and m[2] in functions.values():
            assert m[2] not in counts
            counts[m[2]] = int(m[1].replace(',', ''))
    return counts


out = csv.writer(sys.stdout,lineterminator='\n')
variant=sys.argv[2]
out.writerow(['scope','before',variant,'percent'])
old,new = extract('before'),extract(variant)
for label,fn in functions.items():
    x,y = old[fn],new[fn]
    out.writerow([label,x,y,round((y/x-1)*100,4)])

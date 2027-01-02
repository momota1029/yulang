"""Matched accepted / rejected functions. Keep a tail after the probe."""
from pathlib import Path
import sys

folder = Path(sys.argv[1])
for name, param, yes, no in (
    ('add', 'x:int', 'x + 1', 'x + true'),
    ('cond', 'x:int', 'if true: x else: 2', 'if x: x else: 2'),
    ('call', 'x:int', 'take x', 'take true'),
    ('alias', 'x:bool', 'take 1', 'take x'),
    ('output', 'x:int', 'x', 'true'),
    ('field', 'x:int', '({v:x,}).v', '({v:x,}).absent'),
):
    for tag, value in [('yes',yes), ('no',no)]:
        helper = 'our take (a:int) = a\n' if name in ('call','alias') else ''
        body = [f'our sample ({param}):int =', f'    my suspect = {value}']
        body.extend(f'    my later{i} = {i}+1' for i in range(24))
        body.append('    suspect')
        (folder/f'{name}_{tag}.yu').write_text(helper + '\n'.join(body) + '\n')

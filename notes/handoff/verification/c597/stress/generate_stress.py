#!/usr/bin/env python3
"""Independent parametrized text writer: no Lean AST, spans, or expected tape."""
import itertools,sys
from pathlib import Path
out=Path(sys.argv[1]); out.mkdir(parents=True,exist_ok=True)
for i,(body,where_mode,operand_mode,flavor) in enumerate(itertools.product(
    ['', '雪🙂 — role(out = next)', 'x\t[ : ] = { } --'],
    ['capture','closed','none'],
    ['enum','rec0','recWide'],
    ['usual','underscored','wide'])):
    if flavor=='usual':
        x=f'x{i}'; tag=f'atom{i}'; t=f't{i}'; y=f'y{i}'; yt=f'tag{i}'
    elif flavor=='underscored':
        x=f'_seed_{i}'; tag=f'_atom_{i}'; t=f'_arg_{i}'; y=f'_result_{i}'; yt=f'_tag_{i}'
    else:
        x=f'seedWithLongStem{i}'; tag=f'atomWithLongStem{i}'; t=f'paramWithLongStem{i}'; y=f'azureWithLongStem{i}'; yt=f'colorWithLongStem{i}'
    role=f'Label{i}'; method=f'label{i}'; receiver=f'recv{i}'; keep=f'Keep{i}'
    km=f'keep{i}'; own=f'r{i}'; rec=f'recur{i}'; a=f'a{i}'
    rows=[f'enum {x} = {tag}', f'enum {y} = {yt}',
          f"role {role} '{own}:\n    type out\n    our {receiver}.{method}: () -> str",
          f'impl {role} {x}:\n    type out = {y}\n    our {receiver}.{method} {a} = "{body}"',
          f"role {keep} '{own}:\n    our {receiver}.{km}: () -> str",
          f"""impl {keep} (list '{own}):
    our {receiver}.{km} {a} = "{body}" """[:-1]]
    if where_mode=='capture':
        rows += [f"""impl {role} (list '{own}):
    where '{own}: {role}(out = '{a})
    type out = '{a}
    our {receiver}.{method} {t} = "{body}" """[:-1]]
    elif where_mode=='closed':
        rows += [f"""impl {role} (list '{own}):
    where '{own}: {role}(out = {y})
    type out = {y}
    our {receiver}.{method} {t} = "{body}" """[:-1]]
    rows += [f'my {rec}({t}: int) = {{link: {rec} {t}}}']
    if operand_mode=='enum':
        item=f'{x}::{tag}'
    elif operand_mode=='rec0':
        item=f'{rec} 0'
    else:
        item=f'{rec} {10**35+7*i}'
    rows += [f'my binding{i} = [{item}].{method if operand_mode=="enum" else km} ()']
    (out/f'stress-{i:03}.yu').write_bytes(('\n\n'.join(rows)+'\n').encode())

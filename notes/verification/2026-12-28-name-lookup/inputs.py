"""Control programs for imports, lexical shadowing and small local environments."""
from pathlib import Path
import sys

root = Path(sys.argv[1])


def emit(name, text):
    (root / (name + '.yu')).write_text(text + '\n')


def calls(name):
    terms = ', '.join(f'{name} {i}' for i in range(320))
    return f'my sample () = [{terms}]\nsample ()'


def locals7(names):
    args = ' '.join(str(i) for i in range(7))
    terms = ', '.join(names[i % 7] for i in range(320))
    return f"my pick {' '.join(names)} = [{terms}]\npick {args}"


emit('flat', 'my inc x = x + 1\n' + calls('inc'))
emit('linked', 'mod z:\n    pub inc x = x + 1\nuse z::inc\n' + calls('inc'))
prefix = 'mod z:\n    pub struct pair {x: int}\n'
emit('mixed', prefix + '    pub inc x = x + 1\nuse z::*\n' + calls('inc'))
emit('records', prefix + 'use z::pair as box\nmy sample () = [' +
     ', '.join('box {x: %d}' % i for i in range(320)) + ']\nsample ()')
emit('many', prefix + ''.join(f'    pub put{i} x = x + {i}\n' for i in range(320)) +
     'use z::*\nmy sample () = [' + ', '.join(f'put{i} {i}' for i in range(320)) + ']\nsample ()')
emit('shadow', 'mod z:\n    pub struct box {x: int}\n    pub increment = 1\nuse z::*\nmy total = 0\n' +
     'my total = total + increment\n' * 320 + 'total')
emit('idle', 'mod z:\n    pub struct anchor {x: int}\n' +
     ''.join(f'    pub word{i} = {i}\n' for i in range(1024)) + 'use z::*\nmy answer = 42\nanswer')
emit('crowded', 'mod z:\n' + ''.join(f'    pub struct cell{i} {{x: int}}\n' for i in range(640)) +
     '    pub inc x = x + 1\nuse z::*\n' + calls('inc'))
emit('local7', locals7(list('abcdefg')))
emit('prefix7', locals7(['prefix' * 8 + str(i) for i in range(7)]))

# Calls into a recursive entry keep real call operands in the private bodies.
emit('recursive', 'my sum n = if n == 0: 0 else: n + (sum (n - 1))\n' + calls('sum'))
functions = ('my sum n = if n == 0: 0 else: n + (sum (n - 1))\n'
             'my count n = if n == 0: 0 else: 1 + (count (n - 1))\n')
terms = ', '.join(f'{"sum" if i % 2 == 0 else "count"} {i}' for i in range(320))
emit('alternating', functions + f'my sample () = [{terms}]\nsample ()')

# Vary the visible requests in a branch-heavy handler action.
header = "act ask:\n    our get: () -> int\nact poll:\n    our get: () -> int\n"
for name, entry, last in [
    ("plain", "3", "n"),
    ("forward", "poll::get()", "n"),
    ("resume", "ask::get()", "n"),
    ("mixedarms", "ask::get()", "if n == 0: poll::get() else: n"),
]:
    terms = ", ".join(f"if n == {i}: n + {i} else: n - {i}" for i in range(128))
    expr = f"{{my n = {entry}; my values = [{terms}]; {last}}}"
    inner = f"(catch ({expr}): ask::get(), k -> k 7)"
    src = header + f"catch {inner}: poll::get(), j -> j 11"
    emit(name, src)

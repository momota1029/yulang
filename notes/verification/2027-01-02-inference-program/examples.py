"""Pairs for lexical visibility, order of effects, and precedence under trivia."""
from itertools import product
from pathlib import Path
import sys

dst = Path(sys.argv[1])
private = """struct point {x:int} with:
    my p.add n = p.x + n
    pub p.expose n = p + n
"""
tests = {
    'if':'our add x = if x: (1+2) else: 4\n(add true, add false)',
    'case':'our choose x = case x:\n    [] -> 0\n    _ -> 1\n(choose [],choose [1])',
    'list':'our pair x = [x,x]\n(pair 1, pair "s")',
    'lambda':'our f x = \\y -> (x,y)\nf 1 "s"',
    'block':'our g x = {say x; x}\ng 1',
    'string':'our info x = "v=%{x}"\ninfo 7',
    'bad_if':'our f x = if x: 1 else: 2\nf 0',
    'bad_branch':'our f x = if x: 1 else: true+1\nf false',
    'catch':'error missed:\n    oops str\nour get x = catch fail missed::oops x:\n    missed::oops s, _ -> s\nget "key"',

    'inside':private + '(point {x:3}).expose 2',
    'outside':private + 'point {x:3} + 2',
    'combined':private + '(1+2, (point {x:3}).expose 2)',
    'prefix':'not 1==2\nnot 2==2; - 1+2; -1+2',
    'reject':'not 1 == 2',
    'order':'my $x = 0\n&x += 1+2 * 3\nsay $x',
    'alias':'our both x y = (x+x, x+y, x/2+x/3)\nboth 6 3',
    'compare':'our positive x = x > 0 and 1/x > 0\npositive 0',
    'mixed':'1+2 * 3+4\n10 - 3-1\n1/*x*/+2 * 3',
    'mismatch':'our bad x = x * 1 + true\nbad 1',
    'function':'my f x = x * 10\n2 + f 1+2\n2 + f 1 + 2\n2 + f(1+2)',
}
for op in ('+', '*', '-'):
    spells = [op, f' {op}', f'{op} ', f' {op} ', f'/*gap*/{op}', f'{op}/*gap*/']
    if op == '-':
        spells = [op, ' - ', '/*gap*/- ', ' -/*gap*/']
    tests[f'power_{ord(op)}'] = '\n'.join(f'5{a}4{b}3{c}2'
        for a,b,c in product(spells, ('+', ' * ', ' - '), (' *', '-', '+ ')))
for key, source in tests.items():
    (dst/f'op_program_{key}.yu').write_text(source+'\n')

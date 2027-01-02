"""Closed operator examples and rejections for the existing differential worker."""
from pathlib import Path
import sys

out = Path(sys.argv[1])
cases = {
    'paired': 'our pair x = (((x / 2) / 3) / 4, ((x / 5) / 6) / 7)\n(pair 840, pair 840.0)',
    'recursive': 'our sum n = if n<1: n else: n + sum (n-1)\n(sum 3, sum (3/2), sum 2.5)',
    'bad': 'our inc x = x + 1\ninc true',
    'annotated': 'our inc (x:int) = x+1\ninc 2.0',
    'capture': r"""our f (d:int) =
    my half = 1*d
    my probs = (0..<3).fold []: \a i -> a+[3.0]
    my weight i = probs[2*half-i]+(i-half)*1.0
    weight 1
f 1""",
    'share': 'our inc x = x + 1\nour chain x = inc (x.add 1) + 1\n(chain (1/2), chain 1.5)',
    'project': 'our pair x = (x+1, x / 2)\nour via p = pair p.v\nvia {v:6}',
    'compare': 'our test x = x / 3 < 2\n(test 5, test 6.5)',
    'lists': r"""our total n = (0..<n).fold 0 (\s i -> s+i)
total 5""",
    'nested': r"""our apply f x = f x
our twice f x = apply f (apply f x)
twice (\x -> x / 2) 24""",
}
for n in (4, 64, 256):
    body = ', '.join(['x + 1'] + [str(i) for i in range(n)])
    cases[f'slice{n}'] = f'our many x = ({body})\nmany 3'
for name, code in cases.items():
    (out / f'op_{name}.yu').write_text(code + '\n')

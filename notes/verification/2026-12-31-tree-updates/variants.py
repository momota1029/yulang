"""Exercise both child orders, multiple base/parent tags and late misses."""
from pathlib import Path
from random import Random
import sys

here = Path(__file__).resolve().parent
d = Path(sys.argv[1]).resolve()
d.mkdir()
base = (here.parent/'2026-12-31-call-windows/daily/bst.yu').read_text().split('\n', 1)[1]
tree = base.split('my f n =')[0]
rng = Random(263)
for i, n in enumerate((0, 1, 3, 4, 7, 19, 43, 129)):
    keys = [rng.randrange(-15, 22) for _ in range(n)]
    for order, compare in enumerate(('<', '>')):
        for form, f in enumerate(('insert', r'\t i -> insert(t,i)',
                                  r'\t i -> insert(t,std::int::mod (i*i+19) 37)')):
            src = tree.replace(' < ', ' '+compare+' ')
            src += 'my seed = insert(tree::leaf,5)\n'
            src += f'my xs: list int = {keys}\nmy result = xs.fold seed ({f})\n'
            src += 'say: (walk(seed,7),walk(result,7),result)\n'
            (d/f'case-{i}-{order}-{form}.yu').write_text(src)
for name, body, call in [
        ('later', tree.replace('tree::node(insert(l, k), v, r)',
                               '{say k; tree::node(insert(l,k),v,r)}'), 'insert'),
        ('wide', tree, r'\t i -> insert(t, i*i*i)'),
        ('post', tree, r'\t i -> {my a = insert(t,i); say i; a}')]:
    (d/(name+'.yu')).write_text(body + 'my seed = insert(tree::leaf,5)\n'
        + 'my result = [6,7,8,9,2,1,2000000000].fold seed (' + call + ')\n'
        + 'say: (walk(result,7),seed)\n')
(d/'mixed.yu').write_text('''enum t = a | b | red(t, int, t) | blue(t, int, t)
my add(v:t, k:int): t = case v:
    t::a -> t::red(t::a,k,t::b)
    t::b -> t::blue(t::b,k,t::a)
    t::red(l,x,r) -> if k < x: t::blue(add(l,k),x,r) else: t::red(l,x,add(r,k))
    t::blue(l,x,r) -> if k < x: t::blue(add(l,k),x,r) else: t::red(l,x,add(r,k))
my seed = [7,5,11,4,1].fold t::a add
my result = [8,3,7,0,12,14,11,5].fold seed add
say: (seed,result)
''')
for n in (255, 258):
    (d/f'deep-{n}.yu').write_text(tree +
        f'my result = (0..<{n}).fold tree::leaf insert\nsay: walk(result,7)\n')

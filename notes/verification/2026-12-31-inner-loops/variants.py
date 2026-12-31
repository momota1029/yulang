"""Extra small cases for the Script/VM comparison, independent of timing."""
from pathlib import Path
import sys

out = Path(sys.argv[1])
out.mkdir()
for sign, test in [('up', 'n > 0'), ('down', 'n == 0')]:
    for kind, update in [
        ('swap', 'b,a'),
        ('same', 'b,b'),
        ('subtract', 'b,a-b'),
        ('mod', 'b,std::int::mod a (n-8)'),
        ('divide', 'std::int::div (a-b) (n+2),a'),
        ('float', 'b,a*0.5+b'),
        ('overflow', 'b,a+b'),
        ('zero', 'a,std::int::div b (n-2)'),
    ]:
        start = ('1.0*i,0.25' if kind == 'float' else
                 'i,9223372036854775805' if kind == 'overflow' else 'i,5')
        seed = '0.0' if kind == 'float' else '7'
        call = f'go(n-1,{update})'
        yes, no = (call, 'a') if sign == 'up' else ('a', call)
        src = f'''my go(n,a,b) = if {test}: {yes} else: {no}
my f m = (0..<m).fold {seed} \\s i -> go(std::int::mod i 7,{start})-s
say: f 133
'''
        (out/f'{sign}-{kind}.yu').write_text(src)

sample = (Path(__file__).parent/'cases/give.yu').read_text().replace("4096", "131")
for key, change in [
    ('none', '0'), ('one','1'), ('last', '(if i == 130: 1023 else: 1)'),
    ('exhaust', '(if i == 130: 1024 else: 1)'),
    ('variable', 'std::int::mod i 5'),
]:
    for style, reply in [
        ('cut', 'if s > 14: v+s else: total(k (v+s), s+1)'),
        ('twice', 'total(k (v+s), s+1)'),
    ]:
        src = sample.replace('std::int::mod i 5', change).replace('total(k (v+s), s+1)', reply)
        if style == 'twice':
            src = src.replace('x + out::give n', 'x + out::give n + out::give (n+1)')
        (out/f'{style}-{key}.yu').write_text(src)

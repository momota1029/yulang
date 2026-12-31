"""Trip both signed division exits after substantial native progress."""
from pathlib import Path
import sys

folder = Path(sys.argv[1])
folder.mkdir()
for op in ('div', 'mod'):
    for name, y in [('nonzero', '(-7)'), ('min', '(-1)'),
                    ('variable', '(i - 33001)'), ('zero', '(i - 33000)')]:
        path = folder / f'{op}-{name}.yu'
        path.write_text(f"""my $v = 0
my $n = 0
for i in 0..33000:
    &n = $n+1
    &v = builtin::int_{op} (-9223372036854742808-i) {y}
say: ($n, $v)
""")

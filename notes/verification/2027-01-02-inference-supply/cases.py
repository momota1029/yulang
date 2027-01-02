"""Self-contained cell programs for --report, including errors."""
from pathlib import Path
import sys

out = Path(sys.argv[1])
body = """pub example(flag: bool) = {
    my $r = {say "init"; 9007199254740993}
    my &alias = &r
    my before = $r.show
    if flag: &alias = {say "write"; 2.5}
    (before, $r)
}
example(false)
example(true)
"""
for name, src in {
    'conditional': body,
    'typed': body.replace('$r =', '$r: float ='),
    'integer': body.replace('2.5', '7'),
    'conflict': body.replace('$r =', '$r: int ='),
    'capture': 'our via x = {my $r = x; my old = $r; &r = 2.5; old}\nvia 9007199254740993\n',
    'fixed': 'our via (x:int) = {my $r = x; my old = $r; &r = 2.5; old}\nvia 9007199254740993\n',
    'loop': 'my $r=0.0\nfor i in 0..<4: &r += i\n$r\n',
}.items():
    (out / f"cell_{name}.yu").write_text(src)

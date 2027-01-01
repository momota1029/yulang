"""Later uses with different literal payloads, aliases, shapes and diagnostics."""
from pathlib import Path
import sys

out = Path(sys.argv[1])
out.mkdir()
for stem, seed, later, bad, bodies in (
    ("text", '" x. "', '"y"', "42", (
        'builtin::str_trim x',
        'builtin::str_trim (builtin::str_trim x)',
        'builtin::str_partition x "."',
        'builtin::str_split x "."',
        'builtin::str_starts_with x "a"',
        'x.trim',
        'builtin::str_trim " %{x} "',
        '(x,builtin::str_partition x ".")',
    )),
    ("number", "8", "51", '"bad"', (
        'builtin::int_mod x 7',
        'builtin::int_mod (builtin::int_mod x 17) 7',
        '(x,builtin::int_mod x 7,x)',
        'if x < 0: x else: builtin::int_mod x 7',
    )),
    ("pair", "(8,8)", "(22,33)", '("bad",42)', (
        '(builtin::int_mod x.0 7,x.1)',
        '(x.0,builtin::int_mod x.1 7,x.1)',
        '(builtin::int_mod x.0 7,builtin::int_mod x.1 7)',
    )),
):
    for i, body in enumerate(bodies):
        for j, value in enumerate([seed, later, "v", bad]):
            for k, publish in enumerate(["our third", "my third:bool"]):
                text = f"""my f x = {body}
my v = {later}
our first = f {seed}
our second = f {later}
{publish} = f {value}
say: (first,second,third)
"""
                (out / f"{stem}{i}{j}{k}.yu").write_text(text)

for i, body in enumerate(["x+a", "(a,x,x+a)", "(x+a,x,a)", "(a,x,a)"]):
    for j, arg in enumerate(["1", "2.5", 'true', '"bad"']):
        text = f"""my outer a =
    my inner x = {body}
    (inner 1,inner 2,inner 4)
our first = outer 1
our second = outer {arg}
say: (first,second)
"""
        (out / f"capture{i}{j}.yu").write_text(text)

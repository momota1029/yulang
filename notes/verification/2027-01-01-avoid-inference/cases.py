"""Exercise captured and trailing arguments independently of their applications."""
from pathlib import Path
import sys

root = Path(sys.argv[1])
grid = root / "captures"
cases = root / "locals"
grid.mkdir()
cases.mkdir()
for width in (1, 2, 4, 8, 16, 32):
    names = [f"x{i}" for i in range(width)]
    for uses in (1, 2, 4, 8, 16):
        # The positive occurrences of the captures are visible even at
        # multiple instantiations of the remaining polymorphic argument.
        actual = ["true", "1", '"s"', "2.5"]
        calls = ", ".join("pair " + actual[i % 4] for i in range(uses))
        source = (f"our outer {' '.join(names)} =\n"
                  f"    my pair y = ({', '.join(names)}, y)\n"
                  f"    ({calls})\n"
                  f"say: outer {' '.join(map(str, range(width)))}\n")
        (grid / f"capture{width:02}-{uses:02}.yu").write_text(source)

programs = [
    "our outer x = {my keep a b = (x,a,b); my p=keep true; (p 1,p false)}\nsay: outer 7",
    "our outer x = {my keep a {off=1} b=x+a+b+off; my p=keep 2; p(4)}\nsay: outer 7",
    "our outer x = {my keep a {off=1} b=x+a+b+off; my p=keep 2; p({off:3,},4)}\nsay: outer 7",
    "our outer x = {my keep a b = (x,a,b); keep true}\nmy f = outer 7\nsay: f 2",
    "our outer xs = {my at i = xs[i]; (at 0,at 1)}\nsay: outer [7,8]",
    "struct uid {raw:int}\ncast(x:uid): int = x.raw\n"
    "our outer x = {my g (a:int) = x+a; g (uid {raw:3})}\nsay: outer 2",
    "our outer x = {my g y z = x+y+z; (g 1 2, g 2.5 3)}\nsay: outer 7",
    "our outer x = {my g y z = x+y+z; (g 1 2, g false 3)}\nsay: outer 7",
    "our outer x = {my bad (y:int):int = x + true; x}\nsay: outer 1",
    "act ask:\n    our get: () -> int\nour h x = {my g y = ask::get()+x; g x}\n"
    "say: catch h 4:\n    ask::get (), k -> k 3",
    "my f x = {my $v = x; my get () = $v; &v = 5; get()}\nsay: f 2",
    'say: builtin::str_index_range "abc" (0..<2)',
    "say: builtin::int_mod 9 4",
    "say: builtin::int_mod 9 true",
    "my a = builtin::int_mod 9\nsay: a 4",
    "say: builtin::float_pow 2.0 3.0",
]
for actual in ("4", "true", '"abc"', "4.0", "[]", "(1,2)"):
    for call in ("g 3", "g(3)", "(g 3)", "g: 3"):
        programs.append(f"my test x = {{my g a b = (x,a,b); my k = {call}; k {actual}}}\nsay: test 8")
        programs.append(f"my test x = {{my g a (b:int) = (x,a,b); my k = {call}; k {actual}}}\nsay: test 8")
for i, text in enumerate(programs):
    (cases / f"local{i:02}.yu").write_text(text + "\n")

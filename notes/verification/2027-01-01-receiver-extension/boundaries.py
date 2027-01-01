"""Mix unopened aliases, simultaneous reads, requirements and conflicting producers."""
from itertools import product
from pathlib import Path
import sys

out = Path(sys.argv[1])
out.mkdir(exist_ok=True)
nominal = """struct box {v:int} with:
    our x.stay = box {v:x.v + 1}
    our x.pick = x.v
my need (x:box) = 0
"""
role = """role Size 'a:
    our a.len: int
impl Size str:
    our a.len = 91
"""
cases = [
    (nominal, "(box {v:2}).stay", "x.pick", "need x"),
    (nominal, "(box {v:2}).stay", "x.pick", "x.v"),
    (nominal, "(box {v:2}).stay", "x.pick", "(box {v:7}).pick"),
    (nominal, "(box {v:2}).stay", "x.pick", "x.no_such_field"),
    (nominal, "(box {v:2}).stay", "x.pick", "x.trim"),
    (role, "s.trim", "x.len", "s.len"),
    ("", "s.trim", "x.len", '((x.split ",").join "-").len'),
    ("", "s.trim", "x.len", '((x.split ",").join 1).len'),
    ("", "s.trim", "x.len", "(if flag: x else: true).len"),
    ("", "s.trim", "x.len", "(if flag: x else: s).len"),
    ("", "s.trim", "x.len", "x.sqrt"),
    ("", "16.0.sqrt", "x.sqrt", "(if flag: x else: 1).sqrt"),
    ("", "16.0.sqrt", "x.sqrt", '(if flag: x else: "a").sqrt'),
    ("", 's.split ","', 'x.join "-"', "x[0].len"),
    ("", 's.split ","', 'x.join "-"', '(x.join ",").trim.len'),
]
for i, ((extra, expr, a, b), n, flip) in enumerate(product(cases, [0, 1, 4], [False, True])):
    for _ in range(n):
        expr = f"id ({expr})"
    if flip:
        a, b = b, a
    (out / f"boundary{i:03}.yu").write_text(extra + f"""my id x = x
my f (s:str) (flag:bool) =
    my x = {expr}
    ({a}, {b}, id true)
say: (f " a,b " true, f "c,d" false)
""")

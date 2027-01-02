"""Use after the previous round's cases.py."""
import sys
from pathlib import Path

out = Path(sys.argv[1])
for width in [4, 32, 128]:
    head = (out / f"read{width}.yu").read_text().splitlines()[0]
    for mode, prefix, result in [
        ("alias", "", f"r.v{width//2:03}"),
        ("same", "    my s = r\n", "(r.v000, s.v001, s.v000)"),
        ("copy", "    my s = {..r,v000:true}\n", "(r.v000, s.v000, s.v001)"),
    ]:
        uses = [f"our read{i} x =\n    my r = make x\n{prefix}    {result}" for i in range(48)]
        (out / f"{mode}{width}.yu").write_text(head + "\n" + "\n".join(uses) + "\n")

join = """my make x = {a:x,b:true,c:42}
my extend r = {tag:0,..r}
our read flag x =
    my r = make x
    my s = extend r
    my joined = if flag: s else: {b:false,a:x}
    (r.c,s.c,joined.b,joined.a)
(read true 7,read false 7)
"""
cases = {
    "join": join,
    "missing": join.replace("joined.b", "joined.c"),
    "write": """my make x = {v:7,n:1}
my $p:{v:any,n:int} = make 7
&p.v = (1,true)
$p.n
""",
    "wrong": """my make x = {v:7,n:1}
my $p:{v:any,n:int} = make 7
&p.n = true
$p.v
""",
    "diverge": """my make x = {a:1,b:2,c:x}
my number (x:int) = x
my string (x:str) = x
our read x =
    my r = make x
    my s = r
    (number r.a,string s.b)
read 4
""",
    "aliases": """my make x = {a:1,b:2,c:x}
our read x =
    my r = make x
    my s = r
    my t = {..s,b:true}
    (t.b,r.b,r.c,s.a)
(read 42,read "s")
""",
}
for name, src in cases.items():
    (out / f"extra_{name}.yu").write_text(src)

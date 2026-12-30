"""Compare reconstructed paths with the script and observed executions."""
from pathlib import Path
import sys
out=Path(sys.argv[1]);out.mkdir()
def emit(name,body):
    (out/(name+".yu")).write_text(body+"\n")
tree=r"""enum tree = leaf | node(tree, int, tree)
my add(t: tree, k: int): tree = case t:
    tree::leaf -> tree::node(tree::leaf, k, tree::leaf)
    tree::node(l, v, r) -> if k < v: tree::node(add(l, k), v, r) else if v < k: tree::node(l, v, add(r, k)) else: t
my walk(t: tree, h: int): int = case t:
    tree::leaf -> h
    tree::node(l, v, r) -> walk(r, std::int::mod (walk(l,h)*31+v) 1000003)
"""
def test(key,expr,source=tree,n=150,tail=""):
    emit(key,source+rf"""my input n = (0..<n).fold tree::leaf: \t i -> add(t,{expr})
my a = input {n}
my b = add(a,7)
my c = add(a,-17)
say: (walk(a,5),walk(b,5),walk(c,5),walk(a,3))
{tail}""".strip())
for name,expr,n in [
    ("empty","i",0),("one","i",1),("repeated","13",500),
    ("ascending","i",180),("descending","0-i",181),("deep","i",280),
    ("both","if i < 100: i else: 70-i",202),
    ("random","std::int::mod (i*713) 1031",520),
    ("big","i*987654321987654321987654321",50),
    ("negative","std::int::mod (i*97-712) 79",146)]:
    test(name,expr,n=n)
for key,source in [
    ("reverse",tree.replace("k < v","k > v").replace("v < k","v > k")),
    ("same",tree.replace("else if v < k: tree::node(l, v, add(r, k)) else: t",
                         "else: tree::node(l, v, add(r, k))")),
    ("move",tree.replace("tree::node(add(l, k), v, r)","tree::node(r, v, add(l,k))")),
    ("edit",tree.replace("tree::node(add(l, k), v, r)","tree::node(add(l,k),v+1,r)")),
    ("effect",tree.replace("tree::node(l, v, add(r, k))",'{say k; tree::node(l,v,add(r,k))}')),
    ("delayed",tree.replace("tree::node(add(l, k), v, r)",'{my z = add(l,k); say v; tree::node(z,v,r)}')),
    ("compare",tree.replace("if k < v:",'if ({say k; k < v}):')),
    ("failure",tree.replace("tree::node(l, v, add(r, k))","tree::node(l,v,add(r,std::int::div k (k-69)))")),
]:
    test(key,"std::int::mod (i*31) 71",source,n=72)
emit("text",r"""enum t = nil | row(t, str, t)
my put(k:str,x:t):t = case x:
    t::nil -> t::row(t::nil,k,t::nil)
    t::row(l,y,r) -> if k < y: t::row(put(k,l),y,r) else if y < k: t::row(l,y,put(k,r)) else: x
my show t = case t:
    t::nil -> ""
    t::row(l,y,r) -> show l + "|" + y + show r
my a = ["猫","a","猫","z","👩‍🚀","b","é","é"].fold t::nil: \s x -> put(x,s)
say: show a
say: show (put("犬",a))
say: show a""")
emit("columns",r"""enum t = nil | tree(int,t,t,int)
my add(k:int, x:t):t = case x:
    t::nil -> t::tree(k,t::nil,t::nil,k)
    t::tree(v,l,r,z) -> if k < v: t::tree(v,add(k,l),r,z) else: t::tree(v,l,add(k,r),z)
my total x = case x:
    t::nil -> 0
    t::tree(v,l,r,z) -> v+z+total l + total r
say: total ((0..<150).fold t::nil: \t i -> add(std::int::mod (i*77) 97,t))""")
print(len(list(out.glob("*.yu"))))

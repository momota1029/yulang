"""Exercise repeated keys, both arm orders and ordinary fallbacks."""
from pathlib import Path
import sys

out=Path(sys.argv[1])
out.mkdir()
def emit(name,s):
    (out/(name+".yu")).write_text(s.strip()+"\n")

def run(name,n=87,mod=11,order="a < b",key="k",fresh="7",value="v+3",rev=False,
        initial="prepare",head="",extra="",call="step",keys=None):
    keys = keys or rf"(0..<{n}).map \i -> std::int::mod (i*179+17) {mod}"
    arms = ["    opt::just v -> "+value,"    opt::nil -> "+fresh]
    if rev: arms.reverse()
    body="\n".join(arms)
    emit(name,rf"""use std::data::map::*
{head}
my less (a: int) (b: int) = {order}
my prepare = from_list less [(0,21),(2,9),(5,13)]
my step m k = insert m ({key}): case get m k:
{body}
my input = {keys}
my value = input.fold ({initial}) {call}
my digest m = m.fold 0 \h (k,c) -> h*67 + k*31+c
say: digest prepare
say: digest value
say: get value 0
say: get value 5
{extra}""")
for n in [0,1,2,3,4,5,30,111,256,1097]:
    run("size-"+str(n),n)
for i,op in enumerate(["v-k","k-v","v*v","2*v","k+v","v-1","12-v","v","0","v+v"]):
    run("op-"+str(i),42,13,order="a > b",value=op,rev=i%2==0)
for i,keys in enumerate(["[2,1,3,4,6,5,9,8,7,1]","[5,4,3,2,1,5]","[0,1,2,3,4,5]",
                           "[10,5,8,7,9,11,13,12]","[1,1,1,1,1]"]):
    run("tree-"+str(i),initial="empty less",keys=keys)
run("from-key",value="v+k",fresh="k",rev=True,initial="empty less")
run("wide",n=100,value="v*90000000")
run("order",order="a+8 < b+8")
run("move",key="k+1")
run("twice",value="v*3+k")
run("div",value="std::int::div v (k-2)")
run("branch",value="if k < 3: v else: v-k")
run("changed",head="my shift = 99",value="v+shift")
run("effects",n=10,value="{ say: k; v+1 }")
for direction in ["<",">"]:
    emit("text-"+("ascending" if direction=="<" else "descending"),rf"""my less (a: str) (b: str) = a {direction} b
my bump m k = std::data::map::insert m k: case std::data::map::get m k:
    opt::just v -> v+1
    opt::nil -> 1
my original = std::data::map::insert (std::data::map::empty less) "初" 42
my s = "zero λ é é 初 abcdefghijklmnop z 初 初 zero λ  λ"
my result = (s.split " ").fold original bump
say: std::data::map::get original "初"
say: std::data::map::get result "初"
say: result.fold "" \a (k,v) -> a+k+v.show""")
print(len(list(out.glob("*.yu"))))

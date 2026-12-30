"""Independent row updates, aliases and deliberate exits from the plan."""
from pathlib import Path
import sys

out = Path(sys.argv[1])
out.mkdir()
def emit(name, source):
    (out/(name+".yu")).write_text(source.strip()+"\n")

def run(name, *, n=103, end=11, x="std::int::mod i 11", y="std::int::mod (i*7+2) 11",
        action="b.n+x", extra="", first="", start="rows", last="$xs", cells=""):
    emit(name, rf"""struct item {{k: int,n: int}}
my one = item {{k: 5,n: 7}}
my rows = (0..<{end}).map \i -> item {{k: i,n: i+1}}
my f n =
    my $xs = {start}
    my kept = $xs
    {cells}
    for i in 0..<n:
        my x = {x}
        my y = {y}
        my a = $xs[x]
        my b = $xs[y]
        {first}
        &xs[x] = item {{k: a.n,n: a.k+y}}
        {extra}
        &xs[y] = item {{k: b.k+i,n: {action}}}
    ({last},kept)
say: f {n}""")

for n in (0,1,7,11,63,64,65,256,1025):
    run("size-"+str(n),n=n)
run("last-write",y="x")
run("read-again",extra="my now = $xs[x]",action="now.n+b.k")
run("from-old",action="a.n+b.k")
run("overflow", y="0", x="1", action="b.n*2")
run("past-range", y="if i == 42: 19 else: 5")
run("negative",y="if i == 62: 0-1 else: 3")
run("write-bound",extra="&xs[if i == 65: 15 else: x] = a")
run("divide", action="std::int::div 91 (i-67)")
run("exit",first="if i == 35: last")
run("skip",first="if i == 63: next")
run("effect",extra="if i == 29: say: b.n")
run("cell",cells="my $s = 3",first="&s = $s+i",action="b.n+$s",last="($xs,$s)")
run("one-item",x="0",y="0",start="[one]")
run("shared",x="std::int::mod i 3",y="2",start="[one,one,one]")
run("three",extra="&xs[3] = a")
run("four",extra="&xs[3] = a\n        &xs[1] = b")
run("five",extra="&xs[3] = b\n        &xs[5] = a\n        &xs[2] = b")
run("skip-column",extra="if i > 79: last")
for n in (1,3,4,5):
    fields = ", ".join(f"x{i}: int" for i in range(n))
    init = ", ".join(f"x{i}: i+{i}" for i in range(n))
    step = ", ".join(f"x{i}: x.x{i}+i" for i in reversed(range(n)))
    emit("width-"+str(n),rf"""struct line {{{fields}}}
my f n =
    my $rows = (0..<4).map \i -> line {{{init}}}
    for i in 0..<n:
        my j = std::int::mod i 4
        my x = $rows[j]
        &rows[j] = line {{{step}}}
    $rows
say: f 122""")
print(len(list(out.glob("*.yu"))))

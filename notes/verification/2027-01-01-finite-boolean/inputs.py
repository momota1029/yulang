"""Original row order, with a separate integer for each complete state."""
from pathlib import Path
import sys

root = Path(sys.argv[1])
root.mkdir()


def case(name, w, n, seed, expr, step):
    labels = "abcdefgh"[:w]
    if w == 1:
        code = rf"my a = (0..<{n}).fold {str(bool(seed)).lower()} \a i -> {expr}"
    else:
        bits = ",".join("true" if seed >> i & 1 else "false" for i in range(w))
        names = ",".join(labels)
        code = rf"my ({names}) = (0..<{n}).fold ({bits}) \({names}) i -> {expr}"
    out = "+".join(f"(if {k}: {1<<i} else: 0)" for i,k in enumerate(labels))
    x = seed
    for i in range(n):
        x = step(x, i)
        assert 0 <= x < 1 << w
    (root/f"{name}.yu").write_text(code+"\nsay: "+out+"\n")
    (root/f"{name}.out").write_text(f"{x}\n")


def cells(name, w, n, seed):
    # Ring of w cells. Update each from its left neighbor, itself and its right neighbor.
    labels = "abcdefgh"[:w]
    rows = [f"not ({labels[j-1]} == ({a} or {labels[(j+1)%w]}))"
            for j,a in enumerate(labels)]
    mask = (1<<w)-1

    def step(x, i):
        l = (x<<1 | x>>(w-1)) & mask
        r = (x>>1 | x<<(w-1)) & mask
        return l ^ (x | r)

    case(name, w, n, seed, "("+",".join(rows)+")", step)


carry = """
    my ab = a and b
    my abc = ab and c
    my abcd = abc and d
    my abcde = abcd and e
    my abcdef = abcde and f
    """
successor = "(not a,not (b == a),not (c == ab),not (d == abc),not (e == abcd),not (f == abcde),not (g == abcdef),not (h == (abcdef and g)))"
saturating = "if abcdef and g and h: (a,b,c,d,e,f,g,h) else: "+successor
for n in (63,64,512,4097,65536):
    cells(f"ring{n}", 8, n, 13)
    case(f"counter8_{n}", 8, n, 0, carry+successor, lambda x,i: (x+1)%256)
for n in (64,4097,65536):
    case(f"stop8_{n}", 8, n, 0, carry+saturating, lambda x,i: min(255,x+1))
    case(f"flip{n}", 1, n, 1, "not a", lambda x,i: x^1)
    case(f"arms{n}", 2, n, 2, "if a: (b,not a) else: (not b,a)",
         lambda x,i: (x>>1) if x&1 else 1-(x>>1))

case("equal",2,4097,1,"(a == b,a)",lambda x,i: (x in (0,3))+2*(x&1))
case("short",1,4097,1,"a and not a",lambda x,i: 0)
case("indexed_bit",1,4097,1,"if a: i < 2 else: true",lambda x,i: int(not x or i<2))
case("index_arm",2,4097,1,"if a: (b,a) else: (i == 2,b)",
     lambda x,i: 2+(x>>1) if x&1 else (x&2)+(i==2))
case("last_block",8,4097,255,"if not (g and h): (a,b,c,d,e,f,g,h) else: (not a,b,c,d,e,f,g,h)",
     lambda x,i: x^1 if x&192==192 else x)

for w in range(2,9):
    for n in (65,257):
        for seed in (0,1,1<<(w-1),(1<<w)-1):
            cells(f"grid_{w}_{n}_{seed}",w,n,seed)
for n in (0,1,127,128,254,255,256,257,511,513):
    case(f"edge_wrap_{n}",8,n,0,carry+successor,lambda x,i: (x+1)%256)
    case(f"edge_stop_{n}",8,n,0,carry+saturating,lambda x,i: min(255,x+1))

assert len(list(root.glob("*.yu"))) == 100

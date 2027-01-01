"""Build a complete-state oracle by stepping one edge at a time."""
from pathlib import Path
import sys

out = Path(sys.argv[1])
out.mkdir()


def case(name, n, bits, body, transition):
    labels = "abcdefgh"[:len(bits)]
    names = ",".join(labels)
    initial = ",".join("true" if v else "false" for v in bits)
    answer = "+".join(f"(if {k}: {1 << j} else: 0)" for j,k in enumerate(labels))
    text = rf"my ({names}) = (0..<{n}).fold ({initial}) \({names}) i -> {body}"
    (out / f"{name}.yu").write_text(text + "\nsay: " + answer + "\n")
    for i in range(n):
        bits = transition(i, *bits)
    value = sum(1 << j for j,v in enumerate(bits) if v)
    (out / f"{name}.out").write_text(f"{value}\n")


for n in (63,64,512,4097,65536):
    case(f"reach{n}", n, (0,0,1,0), "(b or d,a,d,c)",
         lambda i,a,b,c,d: (b or d,a,d,c))
    case(f"cycle8_{n}", n, (0,0,0,0,0,0,0,1), "(h or f,a,b or h,c,d,e,f,g)",
         lambda i,a,b,c,d,e,f,g,h: (h or f,a,b or h,c,d,e,f,g))
for n in (64,4097):
    case(f"swap{n}", n, (1,0), "(b,a)", lambda i,a,b: (b,a))
    case(f"both8_{n}", n, (0,1,0,0,0,0,1,1), "(h and g,a,b,c,d,e,f,g)",
         lambda i,a,b,c,d,e,f,g,h: (h and g,a,b,c,d,e,f,g))

case("nested", 4097, (0,1,0,0), "(b or (d or c),a,c or b or a,d)",
     lambda i,a,b,c,d: (b or d or c,a,c or b or a,d))
case("constant", 4097, (0,0,1,0), "(b or c,false,d,true)",
     lambda i,a,b,c,d: (b or c,0,d,1))
case("branches", 4097, (0,1,0,0), "(if a: b or c else: c or b,d,a,b)",
     lambda i,a,b,c,d: (c or b,d,a,b))
case("reuse", 4097, (1,0,0,0), """
    my x = a or b
    my y = x or d
    (c,d,x,y)""", lambda i,a,b,c,d: (c,d,a or b,a or b or d))
case("xor", 4097, (1,1), "(if a: (if b: false else: true) else: b,a)",
     lambda i,a,b: (a != b,a))
case("indexed", 4097, (0,0), "(i < 3,a)",lambda i,a,b: (i < 3,a))
case("hidden", 97, (1,1,1,1,1,1,1,1),
     "(if a and b and c and d and e and f and g and h: false else: a,b,c,d,e,f,g,h)",
     lambda i,a,b,c,d,e,f,g,h: (a and not all((b,c,d,e,f,g,h)),b,c,d,e,f,g,h))
case("complement", 4097, (0,1), "(if a: false else: true,b)",lambda i,a,b: (not a,b))

# Additional dimensions, signs of the branch, and full-state vectors.
for w in range(2,9):
    names = "abcdefgh"[:w]
    for n in (64,65,129):
        for seed in (1,1 << (w-1),(1<<w)-1):
            bits = tuple(bool(seed & (1<<i)) for i in range(w))
            body = []
            for j,a in enumerate(names):
                b = names[(j+1)%w]
                c = names[(j+3)%w]
                body.append(f"if {c}: true else: {b}" if j%3 == 0 else b)
            case(f"vectors_{w}_{n}_{seed}", n, bits, "("+",".join(body)+")",
                 lambda i,*v: tuple(v[(j+1)%w] or (j%3 == 0 and v[(j+3)%w]) for j in range(w)))

assert len(list(out.glob("*.yu"))) == 85

# Signed integer recurrence with a quadratic term. Check both a single
# set bit and a final partial block, with all intermediate values small.
for n in (4096,4097):
    source = "my go n a b c = if n == 0: a else: go (n-1) (b-a) (c-b) (0-c)\n"
    (out/f"signed{n}.yu").write_text(source+f"say: go {n} 1 2 3\n")
    a,b,c = 1,2,3
    for _ in range(n):
        a,b,c = b-a,c-b,-c
    assert a == (-1)**n * (1-2*n+3*n*(n-1)//2)
    (out/f"signed{n}.out").write_text(f"{a}\n")

"""Boundary cases for private integer paths inside reductions."""
from pathlib import Path
import sys

out = Path(sys.argv[1])
out.mkdir()
def emit(name, body):
    (out/f"{name}.yu").write_text(body+"\n")

def body(reduce, step, last="say: f 47", source="0..<129"):
    return f"""my reduce{reduce}
my f n = ({source}).fold 1 \\s i -> {step}
{last}"""

gcd="(a,b) = if b == 0: a else: reduce(b,std::int::mod a b)"
for name, expr in [
        ("left","s + reduce(n,i)"),
        ("right","s - reduce(i,n)"),
        ("both","reduce(i,i) - s"),
        ("reverse","reduce(n,i) - s"),
        ("constant","s + reduce(i,177)"),
        ("product","s * reduce(i,0)"),
        ("unchanged","s + reduce(n,84)")]:
    emit(name, body(gcd,expr,"say: f 84\nsay: f 17\nsay: f (-10)"))
for n in (0,1,63,64,65,127,128,1025):
    emit("size-"+str(n),body(gcd,"s+reduce(n,i)",source=f"0..<{n}"))

emit("arguments",body("(m,x,a,d) = if m > d: reduce(m-1,x+a,a,d) else: x",
                      "s + reduce(i,n,3,2)"))
emit("overflow",body("(i,x,d) = if i == 0: x else: reduce(i-1,x+d,d)",
                     "s + reduce(i,9223372036854775779,n)"))
emit("acc-overflow",body(gcd,"s+reduce(n,i)", "say: f 9223372036854775807"))
emit("late-zero",body("(m,k) = if m == 0: k else: reduce(0,std::int::div k (117-m))",
                      "s + reduce(i,n)"))
emit("signed",body("(m,k) = if m < 0: reduce(m+1,std::int::div k 2) else: k",
                   "s + reduce(i,n)", "say: f (-9223372036854775808)", "(-99)..<72"))
emit("long",body("(m,k) = if m == 0: k else: reduce(m-1,k+1)",
                 "s+reduce(i,n)",source="980..<1053"))
emit("escaping",body("(m,k) = if m == 0: k else: 1 + reduce(m-1,k+1)",
                     "s + reduce(i,n)"))
emit("unpack",body(gcd, "s + reduce(n,ys[i])", source="2..<160")
     .replace("my f n", "my ys = (0..<160).map \\j -> j*2\nmy f n"))
emit("bad-index",body(gcd, "s + reduce(n,ys[i])", source="2..<160")
     .replace("my f n", "my ys = (0..<159).map \\j -> j*2\nmy f n"))
emit("shared",body(gcd,"s+reduce(n,i)",source="xs")
     .replace("my f n","my xs = (0..<350).map \\j -> std::int::mod (j*7) 67\nmy f n"))
emit("effect",r"""my $n = 0
my count m k =
    &n = $n+1
    if m > 0: count (m-1) k else: k
say: (0..<129).fold 1 \s i -> s + count i 17
say: $n""")
print(len(list(out.glob("*.yu"))))

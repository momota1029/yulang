"""Independent reference using the original row order."""
from pathlib import Path
import sys

out = Path(sys.argv[1])
out.mkdir()


def case(name, n, seed, body, step, start=0):
    x = seed
    for i in range(start, start+n):
        x = step(x, i)
    if isinstance(seed, tuple):
        args = "abcdefgh"[:len(seed)]
        names = ",".join(args)
        prefix = f"my ({names}) = "
        initial = "("+",".join(map(str, seed))+")"
        args = f"({names})"
        result = "say: "+"+".join(f"{97**j}*{k}" for j,k in enumerate(names.split(",")))
        answer = sum(97**j*v for j,v in enumerate(x))
    else:
        args, initial, prefix, result, answer = "s", str(seed), "say: ", "", x
    code = rf"{prefix}(({start})..<{start+n}).fold {initial} \{args} i -> {body}"
    (out/f"{name}.yu").write_text((code+"\n"+result).strip()+"\n")
    (out/f"{name}.out").write_text(str(answer)+"\n")


for n in (63, 64, 512, 4096, 65536):
    case(f"paths{n}", n, (0,5),
         "(if a+3 < b+1: a+3 else: b+1, if b+4 > a+2: a+2 else: b+4)",
         lambda x,i: (min(x[0]+3,x[1]+1),min(x[0]+2,x[1]+4)))
    case(f"skip{n}", n, (0,5), "(b, if a+7 > b: a+7 else: b)",
         lambda x,i: (x[1],max(x[0]+7,x[1])))
    case(f"clock{n}", n, 7, "if s-1 > i: s-1 else: i", lambda x,i: max(x-1,i), -19)

case("stairs", 4097, (0,5), "(if i < b: b else: i, if a-4 > 2: a-4 else: 2)",
     lambda x,i: (max(x[1],i),max(x[0]-4,2)), -103)
case("negative_path", 4096, (0,5), "(if a+3 < b+5: a+3 else: b+5, if b-2 > a: a else: b-2)",
     lambda x,i: (min(x[0]+3,x[1]+5),min(x[0],x[1]-2)))
case("bound", 4096, (2**63-1,1), """
    my x = a+3
    my y = b-2
    my best = if x > y: x else: y
    (best, if best > i: best else: i)""",
     lambda x,i: (max(x[0]+3,x[1]-2),max(x[0]+3,x[1]-2,i)))
case("large_path", 4096, 2**85, "if s+1 > i: s+1 else: i", lambda x,i: max(x+1,i))
case("overflow_path", 128, 2**127-1, "if s+1 > i: s+1 else: i", lambda x,i: max(x+1,i))
case("mixed_path", 4096, (0,5), "(if a < b: a else: b, if b > a: b else: a)",
     lambda x,i: (min(x),max(x)))
case("mismatch", 4096, (0,5), "(if a+3 < b+5: a+9 else: b+5,b)",
     lambda x,i: (x[0]+9 if x[0]+3 < x[1]+5 else x[1]+5,x[1]))
case("two_inputs", 4096, (0,5), "(if a < b: a else: b,a+i)",
     lambda x,i: (min(x),x[0]+i))

for width in (3, 4, 8):
    labels = "abcdefgh"[:width]
    body = [f"if {a}+{j+1} < {b}: {a}+{j+1} else: {b}"
            for j,(a,b) in enumerate(zip(labels,labels[1:]+labels[:1]))]
    for n in ((64, 512, 4097) if width == 8 else (4097,)):
        case(f"cycle{width}_{n}", n, tuple(range(width)), "("+",".join(body)+")",
             lambda x,i: tuple(min(a+j+1,b) for j,(a,b) in enumerate(zip(x,x[1:]+x[:1]))))

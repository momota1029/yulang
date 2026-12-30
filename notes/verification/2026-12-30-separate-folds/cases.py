"""Nested reductions. Branch, shape, ordering and checked-fallback cases."""
from pathlib import Path
import sys

def generate(d):
    d.mkdir()
    def put(key,body):
        (d/(key+".yu")).write_text(body+"\n")
    def case(key,initial,outer,seed,inner,width="10",height=73):
        expression=outer.replace("@",f"((0..<{width}).fold ({seed}) \\s k -> {inner})")
        put(key,f"say: (0..<{height}).fold ({initial}) \\t i -> {expression}")
    for width in (0,1,2,3,7,10,63,64,65,127,128,129,255,257,511):
        case(f"width-{width}",7,"t+@",0,"s+i*k",str(width))
    for key,op in enumerate(["t+@","@+t","t-@","@-t","t*@","@*t"]):
        case(f"order-{key}",3,op,5,"s-i+k")
        case(f"float-{key}","0.125",op,"-0.25","s+0.1*i*k")
    for key,expr in enumerate(["s+1","s-k","i-s","s+i*k","k*k+s","s","k",
            "if k < 3: s+i else: s-k","s+std::int::mod (i*k) 5",
            "if s < i: s+3 else: s-2"]):
        case(f"body-{key}",2,"t+@",7,expr)
    case("rounding","1.0e16","t+@","0.0","s+1.0", "9")
    case("negative-zero","-0.0","t+@","-0.0","s+(-0.0)")
    case("float-div","1.0","t/@","1.0","s+i*0.1")
    case("overflow",0,"t+@",0,"s+i*9223372036854775807")
    case("outer-overflow",0,"t+@",0,"s+20000000000000000")
    case("zero-first",0,"t+@",0,"s+std::int::div i k")
    case("zero-later",0,"t+@",0,"s+std::int::mod k (i-51)")
    case("outer-seed",0,"@",'t',"s+i*k")
    case("also-consumed",0,"t+@+t",'t',"s+i*k")
    case("replace",0,"@",17,"s+i*k")
    case("read-previous",0,"t+@",0,"s+t+k",height=20)
    put("repeat",r"""my run n start initial =
    (0..<n).fold initial \t i -> t+(0..<10).fold start \s k -> s+i*k
say: (run 74 3 0, run 74 7 0, run 74 3 1)""")
    put("values",r"""my rows = (0..<123).map: \i -> std::int::mod (i*3) 43
my cols = [3,8,6,2,1,3,9,3,2,6]
say: rows.fold 5 \t i -> t-(cols.fold 3 \s k -> s+i*k)""")
    put("original",r"""say: (0..<20000).fold 0 \t i -> t+(0..<10).fold 0 \s k -> s+i*k""")
    put("effect",r"""my $n = 0
say: (0..<64).fold 0 \t i -> t+(0..<9).fold 0 \s k ->
    &n = $n+1
    s+i*k
say: $n""")

if __name__=="__main__":
    generate(Path(sys.argv[1]))

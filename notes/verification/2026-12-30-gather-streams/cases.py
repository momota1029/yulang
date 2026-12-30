"""Subscripts at block boundaries, failed arithmetic and changed bindings."""
from pathlib import Path
import sys

out = Path(sys.argv[1])
out.mkdir()

def case(name, code):
    (out / (name+".yu")).write_text(code+"\n")

words = r"(0..<512).map \i -> 11*i-5"
for length in [127,128,129,255,256,257,263,383,384,385,511,512,513]:
    case(f"span-{length}", rf"""my xs = {words}
my step (a:list int) = (0..<{length}).map \i ->
    a[std::int::mod (2*i+3) 512]+a[std::int::mod (i*i+7) 479]
say: step xs""")

for name, address in [
    ("negative-div", "300+std::int::div (i-401) 2"),
    ("negative-mod", "25+std::int::mod (i-401) 16"),
    ("negative-base", "25+std::int::mod (i-401) (-16)"),
    ("negative-denom", "256+std::int::div (i-401) (-3)"),
    ("mixed", "std::int::div (i*7) (8+std::int::mod i 5)"),
    ("zero", "std::int::mod (i*i) (503-i)"),
    ("range", "(std::int::div (2*i+1) 2)+3"),
    ("under", "(std::int::div (2*i+1) 2)-1"),
    ("large-int", "std::int::mod (9223372036854775552+i) 256"),
    ("large-mul", "std::int::mod (1+i*36028797018963968) 99"),
    ("shared", "std::int::mod ((i-20)*(i-20)) 351"),
    ("reverse", "511-std::int::mod (33*i) 512"),
    ("bit", "std::int::mod (i*3) 1"),
]:
    case(name, rf"""my xs = {words}
my work (a:list int) = (0..<510).map \i -> a[{address}]
say: work xs""")

case("float",r"""my read (a:list float) = (0..<521).map \i ->
    a[std::int::mod (i+312) 313] + a[std::int::mod (i+5) 313]
my xs = (0..<313).map \i -> 1.25*i
say: read xs""")

case("bool",r"""my read (a:list bool) = (0..<512).map \i ->
    if a[std::int::mod (i+8) 313]: i else: 1-i
my xs = (0..<313).map \i -> std::int::mod i 4 == 0
say: read xs""")

case("captures",rf"""my read (a:list int) (delta:int) (size:int) (n:int) = (0..<n).map \i ->
    a[std::int::mod (delta+2*i) size]
my xs = {words}
my ys = (0..<311).map \i -> 9-i
say: read xs 1 311 513
say: read xs 5 307 513
say: read ys 1 311 513
say: read ys 1 311 512
say: read xs 5 311 513
say: read xs 1 314 513
say: read ys 1 314 513""")

case("translated",rf"""my take (a:list int) (lo:int) =
    (lo..<(lo+267)).map \i -> a[std::int::mod (i*2+19) 400]
my xs = {words}
say: take xs 101
say: take xs 107
say: take xs 101""")

case("shifted",rf"""my take (a:list int) =
    case a:
        [_, ..tail] -> (0..<313).map \i -> tail[std::int::mod (i*2+19) 511]
        _ -> []
say: take: {words}""")

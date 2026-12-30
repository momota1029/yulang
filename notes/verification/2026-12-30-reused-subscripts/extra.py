"""Repeat a plan, change its input or constants, and check the entire output."""
from pathlib import Path
import sys
root=Path(sys.argv[1])
root.mkdir()

def write(key, code):
    (root/(key+".yu")).write_text(code.strip()+"\n")

for op in ["div","mod"]:
    for n,lo,d in [(256,0,1),(261,3,2),(514,17,64),(601,53,105),(529,0,2048),(593,48,512)]:
        write(f"{op}-{d}",rf"""
my take (xs:list int) (k:int) = ({lo}..<{lo+n}).map \i -> xs[std::int::{op} i k]
my data = (0..<812).map \i -> i*i+i
say: take data {d}
say: take data {d+1}
""")
    for d in [0,3,7,512]:
        write(f"failed-{op}-{d}",rf"""
my take (xs:list int) = (0..<512).map \i -> xs[std::int::{op} i {d}]
my data = (0..<3).map \i -> i*i+i
say: take data
""")

first=r"""my take (xs:list int) (lo:int) (k:int) (size:int) (n:int) =
    (lo..<(lo+n)).map \i -> xs[std::int::mod (i*17+k) size]
my a = (0..<350).map \i -> i*29
my b = (0..<350).map \i -> 3-i
my c = (0..<304).map \i -> i*i
"""

calls=["a 0 33 350 401","b 0 33 350 401","a 1 33 350 401","b 1 17 349 401","c 0 32 304 401","c 0 32 304 402"]
for i, call in enumerate(calls):
    calls_here = [f"say: take {s}\n" for s in (call,call,call,calls[(i+1)%len(calls)])]
    write(f"change-{i}",first+"".join(calls_here))
write("source",first+"say: take a 0 33 350 401\n"*2+"say: take b 0 33 350 401")
write("shorter",first+"say: take a 0 33 350 401\n"*3+"say: take c 0 33 350 401")
write("seed",r"""my x = (0..<527).map \i -> i
my step (xs:list int) i = (0..<527).map \j ->
    xs[std::int::mod (j*3+i) 527]+xs[std::int::mod (j*5+i) 527]
say: (0..<9).fold x step""")
write("window",r"""my step (xs:list int) = (0..<511).map \i ->
    (0..<7).fold 0 \s j -> s+xs[std::int::mod (i+j+94) 511]
my ys = (0..<511).map \i -> i-200
say: (0..<6).fold ys \s _ -> step s""")

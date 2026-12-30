"""Scalar integer reductions, sliding tuples and near misses."""
import sys
from pathlib import Path

out = Path(sys.argv[1])
out.mkdir()

def emit(key, src):
    (out / f"{key}.yu").write_text(src.strip() + "\n")

def run(key, lo, end, seed, op):
    emit(key, rf"""my f n = (({lo})..<n).fold ({seed}): \s i -> {op}
say: f ({end})""")

for key, op in [("add","i+s"), ("diff","s-i"), ("swap","i-s"), ("mul","s*i"), ("right","i*s")]:
    for n in (0, 1, 63, 64, 65, 128, 257):
        lo = -311 if n % 2 else 22
        run(f"{key}-{n}", lo, lo + n, "-7", op)
    run(key + "-wide", 5, 108, "9223372036854775817", op)
run("contains-zero", -72, 98, "2", "s*i")
run("past-max", 9223372036854775752, 9223372036854775873, "11", "s+i")
run("both-small", 9223372036854775651, 9223372036854775807, "11", "s+i")
run("zero", -798, -300, "0", "i*s")
run("descending", 10000, 500, "1", "s*i")
run("div-error", -73, 32, "1", "s + std::int::div 7 i")
run("floating", 1, 145, "0.25", "s+i")
run("nonlinear", 22, 229, "-7", "s+i*i")
for i, expr in enumerate(["b,a+b","b,b-a","b,a-b","b,a+a","b,a-a","b+a,a","a-b,a","b-a,a","a+b,b","a+b,a-b","b,a+i"]):
    emit("pair-"+str(i),rf"""my f n = (0..<n).fold (-3,7) \(a,b) i -> ({expr})
say: f 0
say: f 63
say: f 64
say: f 205""")
for i, expr in enumerate(["b,c,a+c","b,c,c-a","a-c,a,b","b,c,a-b","b,c,b+c"]):
    emit("triple-"+str(i),rf"""my f n = (0..<n).fold (-5,3,2) \(a,b,c) i -> ({expr})
say: f 1541""")
emit("captured",r"""my f n = (1..n).fold 0 \s i -> s+n
say: f 120""")
emit("observed",r"""my f n = (1..n).fold 2: \s i ->
    if i == 86: say: s
    s*i
say: f 88""")
print(len(list(out.glob("*.yu"))))

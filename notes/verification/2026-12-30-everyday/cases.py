"""Check subscripts, empty inputs, errors and conditional reads with an independent VM."""
from pathlib import Path
import sys

def generate(folder):
    folder.mkdir()
    def write(name, src):
        (folder/(name+".yu")).write_text(src+"\n")
    inputs = """my xs = (0..<64).map: \\i -> i+2
my wide = (0..<1025).map: \\i -> i*2
my ids = (0..<999).map: \\i -> std::int::mod (i*17) 251
my k = 64
"""
    exprs = {
        "direct":"i",
        "mod":"std::int::mod i 64",
        "div":"std::int::div i 16",
        "shift-mod":"std::int::mod (i+63) k",
        "stride":"std::int::mod (i*7+9) k",
        "tile":"(std::int::mod (std::int::div i 16) 8)*8 + std::int::mod i 8",
        "shared":"(std::int::mod i 8)*8 + std::int::mod i 8",
        "constant":"5",
        "neg-div":"std::int::div (-i) (-16)",
        "neg-rem":"std::int::mod i (-64)",
        "nested":"std::int::mod (std::int::mod (i+6) 256) k",
        "result":"std::int::mod (i+i) 64",
        "read-other":"std::int::mod wide[i] k",
        "join":"if i < 10: 0 else: 1",
        "bound":"std::int::mod (63-i) 64",
        "zero":"std::int::div i (i-i)",
        "late-zero":"std::int::mod i (511-i)",
        "past":"std::int::mod i 65",
        "overflow":"std::int::mod (9223372036854775807+i) 64",
        "overflow-neg":"std::int::mod (-9223372036854775808-i) 64",
        "overflow-product":"std::int::mod (i*4611686018427387904) k",
        "min-rem":"std::int::mod (-9223372036854775808) (i-5)",
    }
    for name,expr in exprs.items():
        for tag,items in [("range","(0..<1024)"),("input","ids")]:
            write(tag+"-"+name,inputs+f"say: {items}.fold 0 \\s i -> s + xs[{expr}]")
    for size in [0,1,3,15,63,64,65,511,512,513,1023]:
        write("size-"+str(size),inputs+f"say: (0..<{size}).fold 0 \\s i -> s+xs[std::int::mod i k]")
    write("used-key",inputs+r"""say: (0..<1000).fold 0 \s i ->
    my j = std::int::mod i 64
    s+xs[j]+j""")
    write("dependent",inputs+r"""say: (0..<1000).fold 0 \s i -> s+xs[std::int::mod s 64]""")
    write("two-captures",inputs+r"""my run m = (0..<513).fold 0 \s i -> s+xs[std::int::mod i m]
say: (run 5,run 64,run 6)""")
    write("skipped-zero",inputs+r"""say: (0..<1000).fold 0 \s i ->
    if i == 63: s
    else: s+xs[std::int::mod i (63-i)]""")
    write("skipped-bounds",inputs+r"""say: (0..<512).fold 0 \s i ->
    if i < 64: s+xs[std::int::mod i 65]
    else: s""")
    write("terminating",inputs+r"""my $end = 0
for i in 0..<999:
    if xs[std::int::mod i 65] > 20:
        &end = i
        last
say $end""")
    write("project",r"""struct row {key:int, spare:str}
my rows = (0..<16).map: \i -> row {key:i,spare:"x"}
say: (0..<1000).fold 0 \s i -> s+rows[std::int::mod (i*5) 16].key""")
    write("reals",r"""my xs = (0..<64).map: \i -> 0.125*i
say: (0..<999).fold 0.0 \s i -> s+xs[std::int::mod (i+7) 64]""")
    write("map",inputs+r"""my ys = (0..<512).map: \i -> xs[std::int::mod i 64]
say: (ys[0],ys[11],ys[511])""")

if __name__=="__main__":
    generate(Path(sys.argv[1]))

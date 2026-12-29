"""Use the actual selection code; replace the three drawing sinks by labels."""
from pathlib import Path
from hashlib import sha256
import os
import subprocess
import sys

header="""struct metrics {tex:bool}
my scaled(size: int, n: int) = std::int::div(size*n+500, 1000)
my extension_em(f: metrics, size: int) = if f.tex: 1000 else: size
my extension_index(f: metrics, size: int) = 0
my tex_assembly(f: metrics, size, symbol, need, axis, index) = 1
my tex_fence(f: metrics, size, symbol, need, axis, index) = 2
my ordinary_fence(f: metrics, size, symbol, need, axis, fixed) = 3
"""

cases="""
for tex in [true,false]:
    my f = metrics {tex:tex}
    for size in [500,599,600,700,999,1000,1440,3000]:
        my x = scaled size 1001
        my y = scaled (extension_em f size) 3001
        for s in ["|","‖","(",")","[","]","{","}","⌊","⌋","⌈","⌉","⟨","⟩","/","∥","abc","","<",">"]:
            for need in [0,x-1,x,x+1,y-1,y,y+1,9000]:
                say: fence_box f size s need 1 false
"""

def check(path,cli,root):
    source=(root/"lib/std/yumark/typeset.yu").read_text()
    path.write_text(header+source[source.index("my fence_box("):source.index("my ordinary_fence(")]+cases)
    data=subprocess.check_output([cli,path],env=dict(os.environ,YULANG_CACHE="off",YUAMI_CACHE="off"),timeout=60)
    labels=list(map(int,data.splitlines()))
    assert set(labels)=={1,2,3} and len(labels)==2560
    print(path.stem,*(labels.count(i) for i in range(1,4)),sha256(data).hexdigest())
    return data

if __name__=="__main__":
    out,cli,before,after=map(Path,sys.argv[1:])
    out.mkdir(exist_ok=True)
    assert check(out/"before.yu",cli,before)==check(out/"after.yu",cli,after)

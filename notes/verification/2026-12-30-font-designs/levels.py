"""Compare previously classified and directly computed sizes on both sides of every cut."""
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import sys

def functions(root):
    src=(root/"lib/std/yumark/typeset.yu").read_text()
    return src[src.index("my tex_points("):src.index("my glyph_index(")]

if __name__=="__main__":
    out,cli,before,after=map(Path,sys.argv[1:])
    old,new=functions(before),functions(after)
    assert new.startswith(old)
    bounds={int(n) for n in re.findall(r"pt < (\d+)",old)}
    assert len(bounds)>=10
    sizes=sorted({0,1,10**15}|{n+i for n in bounds for i in (-1,0,1)})
    points="["+",".join(map(str,sizes))+"]"
    head="for pt in "+points+":\n"
    levels="    for level in [(-2),(-1),0,1,2,3,4,99]:\n"
    direct=old+head+levels+"""        my px = tex_points pt level
        say px
        say: tex_design px
"""
    actual="""struct tex_levels {script:int,nested:int,main_index:int,script_index:int,nested_index:int}
struct metrics {design:int,levels:tex_levels}
"""+new+head+"""    my face = metrics {design:pt,levels:tex_levels_for(pt)}
"""+levels+"""        say: level_points face level
        say: level_index face level
"""
    out.mkdir()
    answers=[]
    for name,source in (("before",direct),("after",actual)):
        path=out/(name+".yu")
        path.write_text(source)
        data=subprocess.check_output([cli,path],env=dict(os.environ,YULANG_CACHE="off",YUAMI_CACHE="off"),timeout=60)
        values=list(map(int,data.splitlines()))
        assert len(values)==16*len(sizes)
        answers.append(values)
        print(name,len(bounds),len(sizes),len(values),sha256(data).hexdigest())
    assert answers[0]==answers[1]

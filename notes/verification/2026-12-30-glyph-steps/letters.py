"""Run the actual Yuami helper on all letter pairs and two controls."""
import hashlib
import os
from pathlib import Path
import subprocess
import sys

spec = r'''
my letters = "abcdefghijklmnopqrstuvwxyzQ!"
for bank in ["ams","ams-lmodern","other"]:
    for pt in [7000,10000,12000]:
        my face = metrics {alphabet:bank, design:pt}
        for level in 0..<4:
            for i in 0..<letters.len:
                my left = std::text::str::index_range_raw letters i (i+1)
                for j in 0..<letters.len:
                    my right = std::text::str::index_range_raw letters j (j+1)
                    say: roman_kern face level 1000 left 1 right
'''


def program(root):
    text = (Path(root)/"lib/std/yumark/typeset.yu").read_text()
    def take(x,y):
        return text[text.index("my "+x+"("):text.index("my "+y+"(")]
    return ("struct metrics {alphabet:str,design:int}\n" + take("maximum","half")
            +take("tex_points","glyph_index")+take("kern_units","token")+spec)


if __name__=="__main__":
    out,cli,old,new=sys.argv[1:]
    out=Path(out)
    out.mkdir(parents=True,exist_ok=True)
    results=[]
    for version,root in [("before",old),("after",new)]:
        path=out/(version+".yu")
        path.write_text(program(root))
        data=subprocess.check_output([cli,path],timeout=180,env=dict(os.environ,YUAMI_CACHE="off",YULANG_CACHE="off"))
        answers=list(map(int,data.splitlines()))
        assert len(answers)==3*3*4*28*28 and min(answers)<0<max(answers)
        print(version,len(answers),min(answers),max(answers),sum(v!=0 for v in answers),hashlib.sha256(data).hexdigest())
        results.append(data)
    assert results[0]==results[1]

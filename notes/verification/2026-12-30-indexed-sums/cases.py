"""Generate ordinary scripts for the three execution routes."""
from pathlib import Path
import sys
def generate(root):
    root.mkdir()
    def emit(key, text):
        (root / f"{key}.yu").write_text(text + "\n")
    header = "struct rec {key:int, other:int}\n"
    rows = r"(0..<521).map: \i -> rec {key:i+1,other:7-i}"
    prefix = header + "my xs = " + rows + "\n"
    for tag, item in (("named","rec {key:i+1,other:7-i}"),
                      ("tuple","(i+1,7-i)"),("anonymous","{key:i+1,other:7-i}")):
        row = (header if tag=="named" else "") + r"my xs = (0..<521).map: \i -> " + item + "\n"
        for label, term in (
            ("front","xs[i].key"),
            ("back","xs[520-i].other"),
            ("adjacent","xs[i+1].key-xs[i].key"),
            ("separate","xs[i].key + xs[i].other + xs[i].key"),
            ("early","xs[i].key"),
            ("firstbad","xs[i-1].key"),
            ("lastbad","xs[i+1].key"),
            ("huge","xs[i+9223372036854775807].key"),
            ("guard","if i>519: 1 else: xs[i+1].key"),
            ("repeated","xs[i].key+xs[i].key"),
            ("reversebad","xs[519-i].key"),
        ):
            if tag=="tuple":
                term = term.replace(".key",".0").replace(".other",".1")
            limit = 520 if label=="adjacent" else 521
            if label=="early":
                body = f"    if {term} > 481:\n        &s = i\n        last"
            else:
                body = f"    &s = $s + ({term})"
            emit(tag+"-"+label,row + f"my $s = 0\nfor i in 0..<{limit}:\n{body}\nsay $s")
            emit(tag+"-fold-"+label,row + f"my add s i = s + ({term})\nsay: (0..<{limit}).fold 0 add")
    for size in [0,1,2,4,17,97,255,256,257,520,521,522]:
        emit(f"size-{size}",prefix+f"my $s = -1\nfor i in 0..<{size}:\n    &s = $s + xs[i].key\nsay $s")
    emit("huge-value",prefix.replace("key:i+1","key:if i==480: 9223372036854775809 else: i")
         + "my $s = 0\nfor i in 0..<521:\n    &s = $s + xs[i].key\nsay $s")
    emit("signs",prefix+"my $s = 9223372036854775807\nfor i in 0..<521:\n    &s = $s + xs[i].other\nsay $s")
    emit("duplicates",prefix+r"""my order = (0..<521).map: \i -> if i==444: 3 else: i
my $s = 0
for i in order:
    &s = $s + xs[i].key
say $s""")
    emit("windows",prefix+"""my ys = case xs:
    [_,_,..rest] -> rest
    _ -> []
my $s = 0
for i in 0..<519:
    &s = $s + ys[i].key
say $s""")
    emit("rebound",prefix+r"""my run ys =
    my $s = 0
    for i in 0..<521:
        &s = $s + ys[i].key
    say $s
run xs
run: (0..<521).map: \i -> rec {key:5-i,other:i}""")
    emit("float",r"""my xs = (0..<521).map: \i -> (i*0.25, i)
my $s = 0.0
for i in 0..<521:
    &s = $s + xs[i].0
say $s""")
    emit("bool",r"""my xs = (0..<521).map: \i -> (i>377, i)
my $s = 0
for i in 0..<521:
    if xs[i].0:
        &s = i
        last
say $s""")
    emit("before-exit",prefix+"""my $hit = 0
for i in 0..<521:
    if xs[i+1].key > 481:
        &hit = i
        last
say $hit""")
    emit("after-exit",prefix+"""my $hit = 0
for i in 0..<521:
    if xs[i+1].key > 777:
        &hit = i
        last
say $hit""")
if __name__=="__main__":
    generate(Path(sys.argv[1]))

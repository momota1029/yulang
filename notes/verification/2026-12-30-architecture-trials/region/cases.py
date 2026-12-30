"""An independent geometry workload, arithmetic guards, and control exits."""
from pathlib import Path
import sys

out=Path(sys.argv[1])
out.mkdir()
def emit(label,s):
    (out/(label+".yu")).write_text(s.strip()+"\n")

points="[(2,5),(7,4),(0-5,7),(2,1),(0,0),(4,29),(2,2)]"
def box(label,points=points,cond="x > 0 and y > 0 and x < 6 and y < 10",body="&r = $r+x*11+y",result="$r",a="u+1",b="v-1",head=""):
    emit(label,rf"""{head}
my f pts =
    my $r = 0
    for (u,v) in pts:
        my x = {a}
        my y = {b}
        if {cond}:
            {body}
    {result}
say: f {points}""")
box("rect")
box("reverse",cond="10 > y and 6 > x and 0 < x and 0 < y")
box("order",cond="y > 0 and x > 0 and x < 6 and y < 10")
box("absent",cond="x < 0 and x > 8 and y > 4")
box("escape",body="last")
box("continue",body="next")
box("print",body="say: x")
box("division",body="&r = std::int::div y (x-3)")
box("never",cond="x < 0 and x > 8",body="&r = std::int::div y (x-x)")
box("lookup",body="&r = $r+[4,6,9,10,11,13][x]")
box("invalid",body="&r = $r+[4,6][x]")
box("overflow",points="[(1,3),(9223372036854775807,1),(2,8)]",cond="x > 0 and y < 11",body="&r = $r+x")
box("negate",a="0-u",b="0-v",points="[(0-1,0-1),(0-9223372036854775808,0),(0-4,7)]",cond="x > 0 and y < 10",body="&r = $r+x*y")
box("other",a="u+v",b="u-v",cond="x > 0 and x*x < 100 or y*y > 9")
box("same",cond="x == y or x+y == 5")
box("long",a="+".join(["u"]*37),b="v+u",cond="x > 2 and x < 302")
box("calls",a="u*v",b="v+u",body="&r = $r+weight x y",head="my weight a b = a*19-b")
box("float",a="u*1.1",b="v+0.25",cond="x > 0.0 and y < 9.75",body="&r = $r+1")
emit("retry",rf"""my f pts =
    my $r = 0
    for (u,v) in pts:
        my x = u+1
        my y = v-1
        if x > 0 and y > 1 and $r == 0:
            &r = 1
            redo
        &r = $r+x+y
    $r
say: f {points}""")
print(len(list(out.glob("*.yu"))))

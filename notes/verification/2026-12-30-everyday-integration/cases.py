"""Additional cross-checks, separate from the timings. See ../*-everyday-instructions/cases.py too."""
import sys
from pathlib import Path

out = Path(sys.argv[1])
out.mkdir()

def emit(key, code):
    (out/(key+".yu")).write_text(code.strip()+"\n")

def send(key, item="i*3-10", state="std::int::mod (s+v*v) 1000003",
         source="0..<n", total="total (numbers 512) 7", body="", pre="", post=""):
    emit("send-"+key, f"""act out:
    our give: int -> ()
my numbers n =
    {pre}for i in {source}:
        {body}out::give ({item}){post}
my total(x: [out] _, s:int) = catch x:
    out::give v, k -> total(k (), {state})
    _ -> s
say: {total}""")

for n in [0,1,63,64,65,255,256,257,4101]:
    send(str(n), total=f"total (numbers {n}) 91")
send("negative","std::int::mod (i-123) (-7)","std::int::div (s-v*13) (-3)", "(-301)..<n")
send("last","i","v")
send("discard","std::int::div 3 (300-i)","s+1")
send("unused","i","s+1",body="my value = std::int::div 10 (211-i)\n        ")
send("bad","std::int::mod (9*i) (199-i)")
send("bad-reply","i","std::int::div (s+v) (431-v)")
send("post","i*5","s+v",post="\n    out::give 101")
send("pre","i","s-v",pre="out::give 73\n    ")
send("two","i","s-v",post="\n    for j in 0..<157: out::give j")
send("side","i","s-v",body='if i == 123: say "seen"\n        ')
send("big","i*1000000000","s+v*v")
send("large","i","s*3-v")
send("words","i+2","s+v",source=r"((1..n).map: \i -> 3*i-11)")
send("middle", "i+5","s-v",source=r"((1..n).map: \i -> 3*i-11)",total="total (numbers 200) (-222)")
send("repeat","std::int::mod i 7", "s+v",total="(total (numbers 130) 123,total (numbers 258) 453)")
emit("send-nested", """act out:
    our give: int -> ()
my numbers n =
    for i in 0..<n: out::give i
my total(x: [out] _, s:int) = catch x:
    out::give v, k -> total(k (), s+v)
    _ -> s
my group n =
    for i in 1..n: out::give (total (numbers (128+i)) 70)
say: total (group 8) 140""")
emit("send-resume", """act out:
    our give: int -> ()
my numbers n =
    for i in 0..<n: out::give i
my total(x: [out] _, s:int) = catch x:
    out::give v, k -> if v == 100: s else: total(k (), s-v)
    _ -> s
say: total (numbers 500) 80""")

def tree(key, a, b="go x a + go x b", ans="s + go i tree", source="1..140"):
    emit("tree-"+key, f"""enum t = leaf int | input | pair(t,t)
my go x z = case z:
    t::leaf k -> k
    t::input -> x
    t::pair(a,b) -> {b}
my run tree = ({source}).fold 0: \\s i -> {ans}
my a = t::pair(t::input,t::leaf 17)
my b = t::pair(t::leaf 3,t::input)
say: run ({a})""")
for name, expr in [("add","go x a + go x b"),("sub","go x a - go x b"),
                  ("mod","std::int::mod (go x a - go x b) 7"),
                  ("product","go x a * go x b"),
                  ("mul-mod","std::int::mod (go x a * go x b) 37")]:
    tree(name, "t::pair(t::pair(a,b),a)", expr)
tree("unused","t::pair(t::input,t::leaf 88)","std::int::div 10 (go x a - go x b)", "s + go i tree * 0")
tree("overflow","t::pair(t::leaf 2000000000,t::pair(t::leaf 1999999999,b))","go x a * go x b")
tree("many","t::pair(a,b)",ans="s - go i tree + go (i-3) tree",source="(-106)..101")
tree("short","t::pair(b,b)",source="1..49")
tree("empty","t::pair(b,b)",source="0..<0")
tree("nest","t::pair(a,t::pair(a,b))",ans="std::int::mod (s * 29 + go i tree) 1009")
emit("tree-reuse",r"""enum t = leaf | pair(t,t)
my ev t k = case t:
    t::leaf -> k
    t::pair(a,b) -> ev a k + ev b k
my run tree = (0..<69).fold 0: \s i -> s + ev tree i
my increase a = t::pair(a,a)
my a = increase (increase (increase t::leaf))
my b = increase (increase a)
say: (run a,run b,run t::leaf,run a)""")

for n in [0,1,63,64,65,128,320,701,702]:
    emit(f"array-{n}",rf"""my left = (0..<702).map: \i -> i+2
my right = (0..<702).map: \i -> 3*i+3
my $work = left
my $sum = 0
for i in 1..{n}:
    my old = $work[i]
    &work[i] = left[i-1]+right[i]
    &sum = $sum+old
say: (left[0],left[701],$work[0],$work[701],$sum)""")
for n, k in [(110, 0), (550, 1), (555, 2)]:
    emit(f"array-capture-{n}",rf"""my build (ys:list int) =
    my scan n =
        my $s = 0
        my $last = 0
        for i in 0..<n:
            &s = $s+ys[i]
            &last = ys[i]
        ($s,$last)
    scan
my a = build ((0..<556).map: \i -> i+1)
my b = build ((0..<{n+k}).map: \i -> i+7)
say: (a 551, b {n}, a 500)""")
emit("array-real",r"""my data = (0..<601).map: \i -> 1.0*i + 0.25
my $a = data
my $b = 0.0
for i in 1..600:
    &a[i] = data[i]+data[i-1]
    &b = $b+data[i]
say: (data[0],data[600],$a[600],$b)""")
emit("array-large",r"""my data = (0..<301).map: \i -> if i == 188: 12345678987654321234567 else: i
my $a = data
my $b = 0
for i in 1..300:
    &a[i] = data[i]+data[i-1]
    &b = $b+data[i]
say: (data[0],data[188],$a[188],$b)""")

for name, suffix in [("show","i.show"),("copy",'"a"'),("plus",'"🙂"+"猫"'),
        ("empty",'""'),("change",'{&s = "lost"; "✓"}'),
        ("other",'$a'),("effect",'{&a = $s; "!"}'),("split",'"́"+"\\r"+"\\n"')]:
    emit("text-"+name, f"""my $a = "p"
my $s = "e"
for i in 0..<150:
    &s = $s + {suffix}
my before = $s
&s = $s + $s
say: (before.len,($s).len,($a).len)
say: before
say: $s""")
print(len(list(out.glob("*.yu"))))

from pathlib import Path
import sys
d=Path(sys.argv[1]);d.mkdir()
def test(key,text):
    (d/(key+".yu")).write_text(text+"\n")
for name,addition in [
    ("calc","$xs + [i*1.0]"),("int","$xs + [i]"),("const","$xs + [1.25]"),
    ("front","[i] + $xs"),("pair","$xs + [i, i+1]"),("bound","$xs + [item]"),
    ("neg","$xs + [-i*0.125]"), ("plus","[i*1.0]")]:
    body="\n        my item = i*1.0" if name=="bound" else ""
    test(name,f"""my build n =
    my $xs: list float = []
    for i in 0..<n:{body}
        &xs {'+=' if name=='plus' else '='} {addition}
    (builtin::length $xs, $xs[0], $xs[n-1])
say: build 512""")
test("alias","""my f n =
    my $xs: list float = []
    for i in 0..<n:
        &xs = $xs + [i]
    my prior = $xs
    &xs = $xs + [n]
    (prior,$xs)
say: f 4""")
test("twice","""my f n =
    my $xs: list float = [3.25]
    for i in 0..<n:
        &xs = $xs + $xs
    $xs
say: f 2""")
test("huge","""my $xs: list float = []
for i in 0..<3:
    &xs = $xs + [9007199254740992+i]
say: $xs""")
test("rhs","""my $xs: list float = [1.0]
my old = $xs
&xs = $xs + {&xs = [9.0]; [2.0]}
say: (old,$xs)""")
test("ref","""my f &a n =
    for i in 0..<n:
        &a = $a + [i]
my $xs: list float = [2.5]
f &xs 4
say: $xs""")

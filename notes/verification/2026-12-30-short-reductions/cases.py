"""Exercise order, orientation, two coordinates, bounds and effects of short inner reductions."""
from pathlib import Path
import sys

out = Path(sys.argv[1])
out.mkdir()


def save(name, code):
    (out / (name + ".yu")).write_text(code + "\n")


def collect(name, body, span="0..<5", seed="2", size=596, result="v"):
    save(name, rf"""my g = (0..<{size}).map \i -> std::int::mod (3*i+7) 17
my work (xs: list int) = (0..<512).map \i ->
    my v = ({span}).fold {seed} \s k -> {body}
    {result}
my ys = work g
say: (ys[0], ys[199], ys[511], ys.fold 0 \s v -> s+v)""")


for width in [0, 1, 2, 3, 5, 8, 9, 10, 15, 16, 17, 24]:
    collect(f"width-{width}", "s + xs[i+k]", f"0..<{width}")
for name, span in [("negative", "(-3)..<3"), ("inclusive", "1..5"), ("start", "2..<9")]:
    collect(name, "s + xs[i+k+3]", span)
for name, expr in [("minus", "s - xs[i+k]"), ("swap", "xs[i+k] - s"),
                   ("product", "s*xs[i+k]"), ("double", "s + xs[i+k] + xs[i+k+1]"),
                   ("div", "s + xs[std::int::div (i+11*k) 2]"),
                   ("edge", "s + xs[std::int::mod (i+593+k) 596]"),
                   ("same", "s+xs[i]"), ("only-k", "s+xs[k]"),
                   ("state-index", "s + xs[s]"), ("other", "s + xs[xs[i+k]]"),
                   ("guard", "if k == 1: s else: s+xs[i+k]"),
                   ("abort", 'if k == 4: builtin::abort "late" else: s+xs[i+k]'),
                   ("later", "s + xs[i+(k*30)]"), ("first", "s+xs[k-1]"),
                   ("zero", "s+xs[std::int::mod i (4-k)]"),
                   ("unused", "(\\_ -> s+xs[i+k]) (std::int::div i (3-k))"),
                   ("wrap", "s+xs[std::int::mod (9223372036854775806+k) 19]")]:
    collect(name, expr)
collect("external", "s + xs[i+k]", seed="i")
collect("overflow", "s+xs[i+k]", seed="9223372036854775806")
collect("outside", "s + xs[i+k]", result="if v > 27 or (v == 21 and xs[i] == 1): 5 else: i")
collect("branch", "s + xs[i+k]", result="if i == 0: v else: v+xs[i]")
collect("poison-dead", "s + xs[i+k]", result="if v == (-1): xs[8000] else: v")
collect("unused-late", "s+xs[std::int::div i (k-3)]", result="i+1")
collect("past-end", "s + xs[i+k]", size=515)
collect("two", "s + xs[i+k]", result=r"v+(0..<3).fold 0 \s j -> s + xs[i+j+2]")
save("again", r"""my work (xs: list int) = (0..<512).map \i ->
    (0..<3).fold 10 \s k -> s - xs[i+k]
my sum (xs: list int) = xs.fold 0 \s i -> s+i
say: sum: work ((0..<520).map \i -> i+7)
say: sum: work ((0..<517).map \i -> i-1)
say: sum: work ((0..<512).map \i -> i+9)""")
save("float", r"""my xs = (0..<520).map \i -> if std::int::mod i 3 == 0: 1.0e16 else: 1.0
my ys = (0..<512).map \i -> (0..<6).fold 0.125 \s k -> xs[i+k] - s
say: (ys[0], ys[1], ys[2], ys[511])""")
save("store", r"""my xs = (0..<520).map \i -> i+1
my $sum = 0
my ys = (0..<512).map \i ->
    (0..<4).fold 0 \s k ->
        &sum = $sum+i+k
        s+xs[i+k]
say: ($sum, ys[0], ys[511])""")
save("torus", r"""my work (a: list int) =
    (0..<512).map \i ->
        my x = std::int::mod i 16
        my y = std::int::div i 16
        my pop = (0..<9).fold 0 \s d ->
            my col = std::int::mod (x+15+std::int::mod d 3) 16
            my row = std::int::mod (y+31+std::int::div d 3) 32
            s+a[16*row+col]
        if pop == 3 or (pop == 4 and a[i] == 1): 1 else: 0
my xs = (0..<512).map \i -> if std::int::mod (i*i+i) 7 == 2: 1 else: 0
say: work xs""")

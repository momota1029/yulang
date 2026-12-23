"""Compare full outputs, termination and diagnostics at column boundaries."""
from pathlib import Path
import runpy
import sys
import tempfile

PREVIOUS = Path(__file__).resolve().parents[1] / "2026-12-23-numeric-traversals/equivalence.py"
run = runpy.run_path(str(PREVIOUS))["run"]


def cases():
    yield "piecewise", r"""use std::stats::*
my study lo step =
    my x = (lo..<35021).map: \i -> (i-173)*step
    my w = (0..<35001).map: \i ->
        if i == 11000: 0.0 else if i < 9000: 2.0 else: i*0.125+0.5
    my update (a,b,c) i = (a+x[i]*w[i],b+x[i]*x[i],c-w[i])
    say (sum x, mean x, sum w, (17..<35001).fold (1.0,-2.0,3.0) update)
    say x
study (-5) 0.25
study 0 (-4.0)
study 1 5.0e-324
""", None
    yield "rounding", r"""my run n offset =
    my xs = (0..<n).map: \i -> if i == 30001: 0.25 else: offset+i
    my step (s,c) x = ((s+x)-x,c+x)
    say: xs.fold (1.0,0.0) step
    say: xs.map: \x -> 1.0/x
run 35001 9007199254740992.0
run 35001 (-34901.0)
run 35001 0.1
""", None
    yield "sign", r"""my zeros k =
    my xs = (0..<35001).map: \i ->
        if i<12000: k*0.0 else: (i-34000)*k
    my ys = xs.map: \x -> x*0.0
    my step (a,b) x = (a+x,b+x)
    say: ys.fold (-0.0,0.0) step
    say: xs.map: \x -> 1.0/x
    say: ys.map: \y -> 1.0/y
zeros (-1.0)
zeros 1.0
""", None
    yield "ordered-writes", r"""my run limit =
    my xs = (0..<35001).map: \i -> i-3
    my $k = 35001
    for i in 0..<35001:
        if xs[i]>limit:
            &k = i
            last
    my $v = 1.0
    for x in xs:
        if x>0 and ($v == 1.0 or x > $v): &v = x*1.0
    say ($v,$k)
run (-4)
run 4093
run 34876
run 36000
""", None
    yield "same-callback", r"""my run k =
    my a = (0..<35003).map: \i -> k*i+4
    my b = (0..<35003).map: \i -> (2*i-k)/11.0
    my mix i = a[i]*b[i]-k
    say: (5..<35003).fold 1.0: \s i -> s+mix i
    say: (5..<35003).map mix
run 3
run (-1)
""", None
    yield "masks", r"""use std::stats::*
my values = (0..<35001).map: \i -> (i-11000)*0.25
my weights = (0..<35001).map: \i -> 1.0/(1.0+i)
my l = (0..<35001).map: \i -> i < 33 or i > 71
my r = (0..<35001).map: \i -> i < 35000 and not (i == 128)
my yes = (0..<35001).map: \i -> not (i < 0)
my no = (0..<35001).map: \i -> i < 0
say: complete_pairs l r values weights
say: complete_pairs no r values weights
say: complete_pairs yes yes values weights
say: select l values
say: fill_missing (-2.0) l weights
say (l,r)
""", None
    yield "gather", r"""my a = (0..<35004).map: \i -> (i-8)/7.0
my ids = (0..<35001).map: \i -> if i < 529: 128 else: 35000-i
say: ids.map: \i -> a[i]
say: ids.fold 0.25: \s i -> a[i]-s
my reordered = (0..<35001).map: \i ->
    if i == 4097: 34870 else if i == 34870: 4097 else: i
my dup = (0..<35001).map: \i -> if i == 34567: i-1 else: i
say: reordered.map: \i -> a[i]
say: dup.map: \i -> a[i]
say a
""", None
    yield "subnormal", r"""use std::stats::*
my a = (0..<35001).map: \i ->
    if i == 25: 1.0e20 else if i == 34999: -1.0e20 else: 5.0e-324
my b = (0..<35001).map: \i -> if i < 19: -0.0 else: 1.0
say (sum a,mean a,pvariance a)
say: (0..<35001).map: \i -> 1.0/b[i]
say: (0..<35001).fold 0.0: \s i -> s+a[i]*b[i]
""", None
    yield "middle-overflow", r"""my xs = (0..<35001).map: \i ->
    if i == 33000: 9223372036854775807 else: i
say: (0..<35001).fold 0: \s i -> s+xs[i]
say: (0..<35001).map: \i -> 2*xs[i]
""", None
    yield "integer-quotient", r"""my run d =
    my xs = ((-17500)..<17501).map: \i -> std::int::mod(79*i,d)*1.0
    my ys = ((-17500)..<17501).map: \i -> builtin::int_div(i,d)
    say (xs,ys)
    say: (0..<35001).fold 0.0: \a i -> a+xs[i]*ys[i]
run (-131)
run 41
""", None
    yield "irregular-selection", r"""use std::stats::*
my xs = (0..<35001).map: \i -> 0.25*std::int::mod(7919*i,16381)-1024.0
my ws = (0..<35001).map: \i -> 1.0+std::int::mod(1601*i,8191)*0.0625
my l = (0..<35001).map: \i -> xs[i]>0.0
my r = (0..<35001).map: \i -> ws[i]<401.0
say: mean xs
say: (9..<34333).fold 0.25: \s i -> s+xs[i]*ws[i]
say: complete_pairs l r xs ws
""", None
    yield "selection-bounds", r"""my run n =
    my a = (0..<35001).map: \i -> if i==n: 35555.0 else: i*0.125
    my b = (17..<34869).map: \i -> a[i]
    my top s x = if s<x: x else: s
    my low s x = if x<s: x else: s
    my valid s x = s and x<4999.0
    say (a.fold (-1.0) top,b.fold 120.0 low,b.fold true valid)
run 0
run 17
run 33000
run 34868
run 35000
""", None
    yield "segment-slices", r"""my run first pivot spike =
    my a = (0..<35009).map: \i -> if i<pivot: 0.0 else: i*0.125+1.0
    my b = (0..<35009).map: \i -> if i==spike: -4200.0 else: 0.5
    my low s i =
        my v = a[i]+b[i]
        if v<s: v else: s
    my $best = 0.0
    for x in a:
        if x<0.0: builtin::abort "negative"
        if x>0.0 and ($best==0.0 or x<$best): &best = x
    say ($best,(first..<35001).fold 8192.0 low)
run 0 17 35008
run 16 17 16
run 17 17 16
run 18 17 35000
run 121 32768 32769
run 121 35008 35001
run 121 35009 121
""", None
    yield "segment-peak", r"""my run offset =
    my a = (0..<35001).map: \i -> 0.5-(i-offset)*(i-offset)
    my high s v = if v>s: v else: s
    my ok s v = s and v<0.0
    say (a.fold (-1.0) high,a.fold true ok)
run 0.0
run 17332.125
run 35000.0
run 35001.0
""", None
    yield "interior-guard", r"""my a = (0..<35001).map: \i -> if i==34561: -1.0 else: i*1.0
my $peak = 0.0
say 28
for x in a:
    if x<0.0: builtin::abort "negative input"
    if $peak<x: &peak = x
say $peak
""", b"negative input"
    yield "unselected-trap", r"""say: (0..<35001).map: \i ->
    if i==34565: 5 else: builtin::int_mod(i, i-34565)
say: (0..<35001).map: \i ->
    builtin::int_div(if i==34563: -9223372036854775808 else: i, -1)
""", None
    yield "late-zero", r"""say 81
say: (0..<35001).map: \i -> builtin::int_div(i+1,i-34565)
""", b"division by zero"
    yield "unused-division", r"""my step (s,c) i =
    my discarded = std::int::mod(i+1,s-34561)
    (s+1,c+i)
say 42
say: (0..<35001).fold (0,0) step
""", b"division by zero"
    yield "ignored-index", r"""my xs = (0..<34197).map: \i -> i*7
say: ((-3)..<35001).map: \i ->
    if i < 0 or i > 34196: 0 else: xs[i]
""", None
    yield "effects", r"""my xs = (0..<35001).map: \i -> i*7
my step a i =
    if i == 34444: say a
    a+xs[i]
say: (0..<35001).fold 0 step
""", None
    yield "zero-weights", r"""use std::stats::*
my xs = (0..<35001).map: \i -> if i < 51: 1.0e300 else: 1.0/(i-25)
my ws = (0..<35001).map: \i -> if i < 51: 0.0 else: (i+1)/7.0
say (weighted_mean ws xs,weighted_pvariance ws xs)
""", None
    yield "denominators", r"""use std::stats::*
my run d =
    my xs = (0..<35001).map: \i -> 1.0/(i+d)
    say: mean xs
    say: mean: xs.map: \x -> x/5.0+0.3
run 1.0
run (-17499.5)
run (-35002.0)
""", None
    for name, expr in (("zero-divisor", "1.0/(i-34556.0)"),
                       ("overflow", "(i+1.0)*5.2e303"),
                       ("tiny-divisor", "1.0/(5.0e-324*(35001.0-i))")):
        yield name, r"""use std::stats::*
my xs = (0..<35001).map: \i -> EXPR
say 16
say: mean xs
""".replace("EXPR", expr), b"expected finite values"
    yield "first-abort", r"""my a = (0..<34999).map: \i -> 2*i
say 91
say: (0..<35001).fold 0: \s i ->
    if i == 33000: builtin::abort "earlier failure"
    s+a[i]
""", b"earlier failure"
    yield "bad-gather", r"""my a = (0..<35001).map: \i -> 2*i
my ids = (0..<35001).map: \i ->
    if i == 33500: -1 else if i == 33501: 99999 else: i
say 12
say: ids.map: \i -> a[i]
""", b"index -1 out of bounds"
    yield "short", r"""my a = (0..<34999).map: \i -> 2*i
my b = (0..<35000).map: \i -> i+1
say 13
say: (0..<35001).fold 0: \s i -> s+b[i]*a[i]
""", b"index 34999 out of bounds"
    for name, bad, error in (("negative", "-1.0", b"negative weight"),
                             ("infinite", "1.0/0.0", b"expected finite values")):
        yield name, r"""use std::stats::*
my xs = (0..<35001).map: \i -> i*7.0
my ws = (0..<35001).map: \i -> if i == 34555: BAD else: 1.0
say 14
say: weighted_mean ws xs
""".replace("BAD", bad), error


def imported(folder, binaries):
    home = folder / "cache"
    home.mkdir(mode=0o700)
    path = folder / "main.yu"
    path.write_text(r"""use mod calculations::*
my run step =
    my x = (0..<35001).map: \i -> i*step
    my y = (0..<35001).map: \i -> if i<200: 0.0 else: i*0.0625+2.0
    say: aggregate x y
run 0.25
run (-1.0)
""", encoding="utf-8")
    module = folder / "calculations.yu"
    for op in ("*", "+", "*"):
        module.write_text(f"""pub aggregate (xs:list float) (ys:list float) =
    my combine a i = a+xs[i]{op}ys[i]
    (0..<builtin::length xs).fold 0.0 combine
""", encoding="utf-8")
        expected = ""
        for step in (0.25, -1.0):
            a = 0.0
            for i in range(35001):
                x = i*step
                y = 0.0 if i < 200 else i*0.0625 + 2.0
                a = a+x*y if op == "*" else a+x+y
            expected += f"{a}\n"
        for binary in binaries:
            for _ in range(2):
                actual = run(binary, path, None, home=home)
                if actual != (0, expected.encode(), b""):
                    raise ValueError(f"changed module {op} in {binary}: {actual!r}")
            if not any((home / "yulang/checked").glob("*.yuc")):
                raise ValueError("no saved image for the user module")
        print("imported", op, expected.splitlines(), flush=True)


def main(binaries):
    with tempfile.TemporaryDirectory() as work:
        imported(Path(work), binaries)
        for name, text, error in cases():
            path = Path(work) / (name + ".yu")
            path.write_text(text, encoding="utf-8")
            baseline = run(binaries[0], path, None)
            code, out, err = baseline
            valid = (code == 0 and not err if error is None
                     else code > 0 and error in err)
            if not valid or not out:
                raise ValueError(f"{name} baseline {code} {err[:400]!r}")
            for binary in binaries[1:]:
                if run(binary, path, None) != baseline:
                    raise ValueError(f"{name} disagrees in {binary}")
            print(name, code, len(out), len(err), flush=True)


if __name__ == "__main__":
    if len(sys.argv) < 3:
        sys.exit("usage: columns.py OLD_YULANG NEW_YULANG [JIT_YULANG]")
    main(sys.argv[1:])

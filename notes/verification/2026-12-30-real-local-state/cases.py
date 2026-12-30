"""Compare the loop backends on scalar cells, aliases, partial commits and vector writes."""
from pathlib import Path
import sys

out = Path(sys.argv[1])
out.mkdir()


def put(name, program):
    (out / (name + ".yu")).write_text(program + "\n")


for label, x, y in [
    ("normal", "1.0", "0.25"),
    ("minus-zero", "(-0.0)", "0.0"),
    ("subnormal", "5.0e-324", "1.0"),
    ("inf", "1.0 / 0.0", "0.0"),
    ("nan", "0.0 / 0.0", "1.0"),
    ("large", "1.0e308", "1.0e308"),
]:
    for size in [64, 32771]:
        put(f"{label}-{size}", f"""my $x = {x}
my $y = {y}
my $count = 0
for i in 0..<{size}:
    &x = ($x - $y)*1.25
    &y = $y + $x/4.0
    if $x < $y: &count = $count+1
say: ($x, $y, $count, $x == $x, 1.0/$x)""")

for n in [0, 1, 2, 17, 64, 511, 32767, 32768, 32769]:
    put(f"unit-{n}", f"""my $x = 1.0
my $y = 0.0
for i in 0..<{n}:
    &y = $y - $x
    &x = $x + $y
say: ($x, $y)""")

put("swap", """my $a = 0.5
my $b = -2.0
for i in 0..<33123:
    my old = $a
    &a = $b
    &b = old
say: ($a, $b)""")
put("signed-zero", """my $x = 0.0
for i in 0..<33001:
    &x = $x * (-1.0)
say: 1.0 / $x""")
put("branch", """my $x = 2.0
my $y = 0.5
for i in 0..<33001:
    if $x > 3.0: &x = $x - 1.5
    else: &x = $x + $y
say: $x""")
put("exit", """my $x = 0.5
for i in 0..<33100:
    &x = $x + 3.25
    if i == 31017: last
    &x = $x - 3.0
say: $x""")
put("middle", """my $x = 0.0
for i in 0..<33000:
    &x = $x + 0.25
    if i == 32819: say: $x
    &x = $x + 0.5
say: $x""")
put("late-big", """my $n = 9223372036854743001
my $v = 0.0
for i in 0..<33001:
    &v = $v + 0.5
    &n = $n + 1
say: ($v, $n)""")
put("fused-rounding", """my $x = 1.0000000000000002
my $y = 0.9999999999999999
my $v = 0.0
for i in 0..<35000:
    &v = $v + ($x*$y - 1.0)
say: $v""")
put("call", """my run (start: float) (step: float) =
    my $x = start
    for i in 0..<33009: &x = $x + step
    $x
say: run 2.0 0.001
say: run 7.0 (-0.25)""")
put("same", """my step &x &y =
    for i in 0..<33009:
        &x = $x + 0.5
        &y = $y - $x
my $p = 2.0
my $q = 1.0
step &p &q
say: ($p, $q)
step &p &p
say: ($p, $q)""")
put("vector", r"""my $a = (0..<33100).map \i -> i*0.25
my b = $a
for i in 1..<33098: &a[i] = ($a[i-1] + $a[i+1])*0.375
say: ($a[31560], $a[33097], b[31560], b[33097])""")
put("store", r"""my $a = (0..<33050).map \i -> 0.0*i
my $v = 0.25
for i in 0..<33050:
    &a[i] = $v
    &v = $v + 0.5
say: ($a[33049], $v)""")
put("past", r"""my $a = (0..<33050).map \i -> 0.0*i
for i in 0..<33051: &a[i] = 3.125
say: $a[777]""")

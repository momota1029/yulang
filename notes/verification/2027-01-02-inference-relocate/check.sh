#!/usr/bin/env bash
set -euo pipefail
p=$1
dir=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$p/cases"
cat >"$p/cases/alias.yu" <<'YU'
my put &r &s = {&r=1; &s=2; $r}
my at &a &b = put &a &b
my $u=0
my $v=0
say: (at &u &u,at &u &v,at &v &u,at &v &v)
YU
cat >"$p/cases/weak.yu" <<'YU'
my id2=(\f -> f) (\x -> x)
my f x = id2 x
if f true: f 1 + 1 else: 0
YU
sed '1cmy id2 x = x' "$p/cases/weak.yu" >"$p/cases/poly.yu"
cat >"$p/cases/put.yu" <<'YU'
use std::list::*
my $p:list (list int)=[[1,2]]
my $q:list (array int)=[[8,2]]
my put &a &b = {&a[0][1]=1; &a[0] = $b[0]}
my relay &a &b = put &a &b
relay &p &q
$p
YU
sed 's/relay &p &q/relay \&q \&p/' "$p/cases/put.yu" >"$p/cases/reversed.yu"
cat >"$p/cases/exit.yu" <<'YU'
my leave x = return x
my inside f = sub: { f 5; 2 }
say: sub: { inside leave; 3 }
YU
sed '3cinside leave' "$p/cases/exit.yu" >"$p/cases/unhandled.yu"
cat >"$p/cases/capture.yu" <<'YU'
my outer x =
    my add y = x+y
    my twice z = add z + add z
    twice (x+1)
say: (outer 1,outer 2,outer 1,outer 2)
YU
cat >"$p/cases/writer.yu" <<'YU'
my ys = [1]
my pin xs = {my z:list float=xs; ()}
pin ys
my check:list float=ys
check
YU
sed 's/my check:list float/my check:list int/' "$p/cases/writer.yu" >"$p/cases/incompatible.yu"
cat >"$p/cases/callback.yu" <<'YU'
my apply f x = f x
my inc x = x+1
my square x = x*x
my through f x = apply f (x+0)
say: (through inc 2, through square 2, through inc 3, through inc 4)
YU
cat >"$p/cases/control.yu" <<'YU'
my $n = 0
for i in 0..<5:
    &n = $n+1
    if $n < 3: redo
    if i == 2: next
    if i == 4: last
    say i
say $n
YU
cat >"$p/cases/repeat.yu" <<'YU'
my probe(s: str) =
    (s.contains "e", s.contains "e", s.contains "e", s.contains "e", s.contains "E")
say: probe "e"
YU
# Also use the preceding experiment's counterexample unchanged.
awk '/^cat >.*cases\/cut.yu.*<</ {copy=1;next} copy && /^YU$/ {exit} copy' \
    "$dir/../2027-01-02-inference-expand/check.sh" >"$p/cases/cut.yu"
test -s "$p/cases/cut.yu"
files=("$p"/cases/*.yu)
[[ ${#files[@]} == 14 ]]
for name in "${@:2}";do
    bin="$p/bench/$name"
    timeout 120 "$bin" --report "${files[@]}" >"$p/$name.report"
    cmp "$p/base.report" "$p/$name.report"
    YU_EXPAND=events timeout 120 "$bin" --focus "${files[@]}" >"$p/$name.focus" 2>"$p/$name.details"
    cmp "$p/base.focus" "$p/$name.focus"
    if [[ $name == trial ]];then
        YU_EXPAND=events timeout 120 "$bin" --report "${files[@]}" >"$p/shadow.report" 2>"$p/shadow.details"
        cmp "$p/base.report" "$p/shadow.report"
        YU_EXPAND=events timeout 150 "$bin" --check >"$p/shadow.check" 2>"$p/shadow.log"
        cmp "$p/base.check" "$p/shadow.check"
        (cd "$p";sha256sum base.check base.report base.focus > checks.txt)
    fi
done

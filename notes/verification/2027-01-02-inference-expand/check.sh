#!/usr/bin/env bash
set -euo pipefail
P=$1
mkdir -p "$P/cases"
cat >"$P/cases/unit.yu" <<'YU'
my $n = 0
for i in 0..<4:
    for x in [1,2]:
        &n = $n + i*x
say $n
YU
cat >"$P/cases/callback.yu" <<'YU'
my visit xs f =
    for x in xs: f x
visit [1,2]: \x -> say (x+2)
visit ["a","b"]: \s -> say s
YU
cat >"$P/cases/control.yu" <<'YU'
my $n = 0
for i in 0..<5:
    &n = $n + 1
    if $n < 3: redo
    if i == 2: next
    if i == 4: last
    say i
say $n
YU
cat >"$P/cases/error.yu" <<'YU'
my visit xs =
    for x in xs:
        my y: int = x
        say y
visit [1,2]
visit [false]
YU
cat >"$P/cases/nonunit.yu" <<'YU'
for i in 0..<4: i+1
for x in [1,2]: (x,x)
YU
cat >"$P/cases/nested.yu" <<'YU'
my $n = 0
for 'outer i in 1..3:
    for j in 1..2:
        &n = $n+1
        if i == 2: 'outer.next
        say j
say $n
YU
cat >"$P/cases/after.yu" <<'YU'
my $n = 0
for i in 0..<2: &n = $n + i
my x: bool = $n
say x
YU
cat >"$P/cases/cut.yu" <<'YU'
struct duo 'a { left: 'a, right: 'a } with:
    impl Fold:
        type item = 'a
        our p.fold z f = f (f z p.right) p.left
my xs = duo {left:1,right:2}
sub:
    for i in xs: ()
    (return 1, 2)
YU
cat >"$P/cases/cut2.yu" <<'YU'
sub:
    for i in [(1,true),(2,false)]: ()
    (return 1, 2)
YU
# Visibility across a callback, both spellings and the iterable boundary.
python3 -B - "$P" <<'PY'
import re, sys
from pathlib import Path
s = Path("crates/yu-core/tests/script_rows/loops.rs").read_text()
for i, source in enumerate(re.findall(r'r#"(.*?)"#', s, re.S)[:3]):
    (Path(sys.argv[1]) / "cases" / f"visible{i}.yu").write_text(source+"\n")
PY
files=("$P"/cases/*.yu)
[[ ${#files[@]} == 12 ]]
for mode in "${@:2}"; do
    export YU_TRIAL=$mode
    binary="$P/bench/trial"
    if [[ $mode == base ]]; then binary="$P/bench/base"; fi
    timeout 120 "$binary" --report "${files[@]}" > "$P/$mode.report"
    cmp "$P/base.report" "$P/$mode.report"
    if [[ $mode == on ]]; then
        YU_FLOW_LOG=count timeout 120 "$binary" --focus "${files[@]}" >"$P/on.focus" 2>"$P/on.focus.log"
        YU_FLOW_LOG=count timeout 120 "$binary" --check >"$P/on.check" 2>"$P/on.log"
        cmp "$P/base.check" "$P/on.check"
        (cd "$P"; sha256sum base.check base.report on.log on.focus on.focus.log >checks.txt)
    fi
done
# Check the control-flow counterexample separately. Its discrepancy is intentional.
if [[ " $* " == *" on "* ]]; then
    for m in base cut on; do
        binary="$P/bench/trial"
        if [[ $m == base ]]; then binary="$P/bench/base"; fi
        YU_TRIAL=$m timeout 60 "$binary" --focus "$P/cases/cut.yu" "$P/cases/cut2.yu" \
            >"$P/$m.cut" 2>"$P/$m.cut.log"
    done
    cmp "$P/base.cut" "$P/on.cut"
    grep -q '^cut.yu Err(.*range: 163\.\.201, cause: InconsistentTypes' "$P/base.cut"
    grep -Fqx 'cut.yu Ok(([], []))' "$P/cut.cut"
    diff <(tail -1 "$P/base.cut") <(tail -1 "$P/cut.cut")
    YU_TRIAL=audit YU_FLOW_LOG=count timeout 120 "$P/bench/trial" --check >"$P/audit.check" 2>"$P/audit.log"
    cmp "$P/base.check" "$P/audit.check"
    cmp "$P/on.log" "$P/audit.log"
    (cd "$P"; sha256sum base.cut cut.cut >>checks.txt)
fi

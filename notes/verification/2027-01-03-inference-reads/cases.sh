#!/usr/bin/env bash
set -euo pipefail
p=$1
dir=$(cd "$(dirname "$0")" && pwd)
bash "$dir/../2027-01-02-inference-labels/cases.sh" "$p"
mkdir -p "$p/context"
cat >"$p/context/same.yu" <<'YU'
my f (s: str) =
    my xs = std::text::str::to_bytes s
    my mix a i = std::int::mod (31*a + std::text::bytes::index_raw xs i) 65537
    (0..<xs.len).fold 0 mix
my via s = f (s.trim)
say: (via " a", via "bc", via "", via "z", via "test")
YU
head -5 "$p/context/same.yu" > "$p/context/int_return.yu"
cat >>"$p/context/int_return.yu" <<'YU'
my leave s = return (via s)
say: sub: {leave "z"; 2}
say: sub: {leave "b"; 3}
say: sub: {leave "a"; 4}
YU
cat > "$p/context/effect.yu" <<'YU'
act ask:
    our get: () -> int
our run(n: int, action: [ask] _) = catch action:
    ask::get(), k -> run(n, k n)
    v -> v
our f(x: int) = (0..<x).fold 0 (\a i -> a + ask::get())
our via (x: int) = f (x+0)
say: run(7, via 2)
say: run(9, via 2)
say: run(8, via 3)
YU
sed '$cvia 1' "$p/context/effect.yu" > "$p/context/missing.yu"
cat > "$p/context/closed-over.yu" <<'YU'
my invoke f x = f (x+0)
my check n =
    my inside (x: int) = (0..<x).fold n (\a i -> a + i)
    invoke inside 4
say: (check 1, check 2, check 3, check 4)
YU
head -5 "$p/context/effect.yu" > "$p/context/boundary.yu"
head -5 "$p/context/same.yu" >> "$p/context/boundary.yu"
cat >> "$p/context/boundary.yu" <<'YU'
my with_number x = (via x) + ask::get()
say: run(1, with_number " a")
say: run(9, with_number " b")
say: run(2, with_number " c")
say: run(3, with_number " d")
YU
cat > "$p/context/rotate.yu" <<'YU'
act ask:
    our get: () -> int
our run(n: int, action: [ask] _) = catch action:
    ask::get(), k -> run(n, k n)
    v -> v
our go(n: int, f: () -> int, g: () -> int): (int, int) =
    if n == 0: (f(), g()) else: go(n-1, g, f)
our left() = 100 + ask::get()
our right() = 200 + ask::get()
say: run(9, go(0, left, right))
say: run(9, go(1, left, right))
say: run(8, go(2, left, right))
YU
cat > "$p/context/scope.yu" <<'YU'
my go (x: int) =
    my emit y = return (y+1)
    (0..<x).fold 0 (\a i -> emit i)
my via x = go (x+0)
say: sub: {via 2; 3}
say: sub: {via 1; 4}
say: sub: {via 0; 5}
YU
head -5 "$p/context/same.yu" >"$p/context/bad-use.yu"
cat >>"$p/context/bad-use.yu" <<'YU'
my a = via "1"
my b = via "2"
my c = via "3"
my d: str = via "4"
(a,b,c,d)
YU
sed 's/d: str/d: int/' "$p/context/bad-use.yu" >"$p/context/good-use.yu"
cat > "$p/context/boolean.yu" <<'YU'
my f (x: int) = (0..<x).fold 0 (\a i -> true)
my via x = f (x+0)
say: (via 1, via 2, via 0, via 3, via 0)
YU
files=("$p"/cases/*.yu "$p"/extra/*.yu "$p"/widen/*.yu "$p"/context/*.yu)
for mode in "${@:2}";do
    exe=${PROBE:-trial}
    if [[ $mode == base ]];then exe=base;fi
    YU_READS=$mode timeout 125 "$p/bench/$exe" --report "${files[@]}" >"$p/$mode.report" 2>"$p/$mode.report.log"
    cmp "$p/base.report" "$p/$mode.report"
    YU_READS=$mode YU_EXPAND=events timeout 125 "$p/bench/$exe" --focus "${files[@]}" >"$p/$mode.focus" 2>"$p/$mode.details"
    cmp "$p/base.focus" "$p/$mode.focus"
done

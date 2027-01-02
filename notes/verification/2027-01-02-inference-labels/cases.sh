#!/usr/bin/env bash
set -euo pipefail
p=$1
here=$(cd "$(dirname "$0")" && pwd)
bash "$here/../2027-01-02-inference-relocate/check.sh" "$p"
mkdir -p "$p"/{widen,extra}
for result in true '"s"' 0.5;do
    name=${result//\"/}
    for count in once twice;do
        tail='f n'
        if [[ $count == twice ]];then tail='(f n, f n)';fi
        printf 'my f (x: int) = (0..<x).fold 0 (\\a i -> %s)\nmy n = 1+1\n%s\n' "$result" "$tail" > "$p/widen/$name-$count.yu"
    done
done
cat >"$p/widen/outer.yu" <<'YU'
my f (x: int) = (0..<1).fold false (\a i -> x)
my h (x: int) = f (x+0)
my g (x: int) = f x
my a = 1+1
my b = 3+4
(h a, g b, g a, b+1)
YU
cat >"$p/widen/empty.yu" <<'YU'
my f (x: int) = (0..<x).fold 0 (\a i -> true)
my n = 1+1
my z = 1-1
(f n, f z, f n)
YU
cat >"$p/extra/wrong.yu" <<'YU'
my f (x: int) = (0..<x).fold 0 (\a i -> true)
my n = 1+1
(f n, f n + 1)
YU
cat >"$p/extra/loop.yu" <<'YU'
my h (s: str) =
    my xs = std::text::str::to_bytes s
    my mix a i = std::int::mod (31*a + std::text::bytes::index_raw xs i) 65537
    (0..<xs.len).fold 0 mix
my via s = h s
my text x = via (x.trim)
say: (text "a", text "abc", text "", text "ab")
YU
cat >"$p/extra/key.yu" <<'YU'
my f (s: str) =
    my xs = std::text::str::to_bytes s
    my mix a i = std::int::mod (31*a + std::text::bytes::index_raw xs i) 65537
    (0..<xs.len).fold 0 mix
my via s = f s
say: (via "a", via "a", via "a", via "a", via "b")
YU
for name in "${@:2}";do
    bin="$p/bench/$name"
    files=("$p"/cases/*.yu "$p"/extra/*.yu)
    timeout 120 "$bin" --report "${files[@]}" >"$p/$name.report"
    cmp "$p/base.report" "$p/$name.report"
    YU_EXPAND=events timeout 120 "$bin" --focus "${files[@]}" >"$p/$name.focus" 2>"$p/$name.details"
    cmp "$p/base.focus" "$p/$name.focus"
    timeout 120 "$bin" --report "$p"/widen/*.yu >"$p/$name.wide"
    if [[ $name == trial ]];then
        cmp "$p/base.wide" "$p/trial.wide"
        YU_EXPAND=events timeout 120 "$bin" --report "${files[@]}" >"$p/shadow.report" 2>"$p/shadow.details"
        cmp "$p/base.report" "$p/shadow.report"
        YU_EXPAND=events timeout 150 "$bin" --check >"$p/shadow.check" 2>"$p/shadow.log"
        cmp "$p/base.check" "$p/shadow.check"
    fi
done

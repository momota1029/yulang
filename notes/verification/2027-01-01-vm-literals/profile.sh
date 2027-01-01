#!/usr/bin/env bash
# Run from the repository root. Use the same CPU for each version.
set -euo pipefail
ulimit -s 65536
d=$(realpath "$1")
export YUMARK_FONTS="$d/fonts" SOURCE_DATE_EPOCH=1800000000
unset YUAMI_CACHE YULANG_CACHE YUMARK_BODY_FONTS
profile() (
  export XDG_CACHE_HOME="$d/profile-$1"
  mkdir -m700 "$XDG_CACHE_HOME"
  cd "$d/input/math"
  tag="$d/$1"
  date -u
  timeout 30 taskset -c 2 "$tag" article.yu -o "$tag-math.pdf"
  f=("$XDG_CACHE_HOME"/yulang/checked/*.yuc)
  test -f "${f[0]}";touch -d @1000000000 "${f[0]}"
  for i in 1 2 3;do
    timeout 15 taskset -c 2 perf record -q -e cpu-clock:u -F 4501 -o "$tag.$i.data" -- "$tag" article.yu -o "$tag-test.pdf"
    cmp "$tag-test.pdf" "$d/before-math.pdf"
    test "$(stat -c %Y "${f[0]}")" = 1000000000
    perf report -i "$tag.$i.data" --percent-limit 0.5 --stdio --no-children > "$tag.$i.perf"
    sed -nE 's/^ +([0-9.]+%) +.*\[\.\] (.*)$/\1 \2/p' "$tag.$i.perf"|cut -c1-195 > "$tag.$i.txt"
    head -4 "$tag.$i.txt"
  done
  date -u
)
profile "$2"

#!/usr/bin/env bash
# Separate instruction counts and allocator requests from timing.
set -euo pipefail
v2=$(realpath "$1")
src=$(realpath "$2")
out=$3
mkdir "$out"
out=$(realpath "$out")
cpu=$4
name=$5
shift 5
ulimit -s 65536
export YUAMI_CACHE=off YULANG_CACHE=off
sed -e '/^my a0_ = clock::now()/d' -e '/^my b0_ = clock::now()/,$d' "$v2/ev/$name.yu" >"$out/$name.yu"
test "$name" = harmonic
python3 -B - <<'PY' >"$out/$name.out"
from decimal import Decimal
from fractions import Fraction
print(Decimal.from_float(float(sum(Fraction(1, i) for i in range(1, 301)))))
PY
dated=notes/verification/2026-12-30
for opt in "$@"; do
    label=${opt%%=*}
    lib=$(realpath "${opt#*=}")
    d=$out/$label
    mkdir "$d"
    bash notes/verification/2026-12-29-word-counts/link.sh "$dated-reuse-integers/count.rs" "$lib" "$d/count"
    taskset -c "$cpu" "$d/count" "$out/$name.yu" >"$d/requests.tsv"
    (cd "$src" && LIB="$lib" BIN="$d" bash build.sh yuami run)
    bash "$dated-everyday-instructions/profile.sh" "$v2" "$d/run" "$d/cost" "$cpu" "$name"
done

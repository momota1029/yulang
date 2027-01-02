#!/usr/bin/env bash
set -euo pipefail
d=$(realpath "$1")
out="$d/access-$2"
mkdir "$out"
cd "$d/probe"
unset YUAMI_STANDARD_HEADERS
export YUAMI_CACHE=off YULANG_CACHE=off YUMARK_FONTS="$d/fonts" SOURCE_DATE_EPOCH=1800000000
ulimit -s 65536
run() {
    local name=$1
    shift
    timeout 70 taskset -c "${CPU:-8}" "$d/dev/debug/yuami" "$@" >"$out/$name.out" 2>"$out/$name.trace" || { tail -10 "$out/$name.trace"; exit 1; }
    wc -l "$out/$name.trace"
}
for name in math paper;do
    (cd "$d/input/$name";run "$name" article.yu -o "$out/$name.pdf")
done
run fit run --depth 65536 examples/22_variable_fit.yu
run rows run --depth 65536 notes/verification/2027-01-01-vm-literals/rows.yu
for name in 10_effect_handler playground/record-choice playground/step-search; do
    run "${name##*/}" run --depth 65536 --print-roots "examples/$name.yu"
done
sha256sum "$out"/*.pdf

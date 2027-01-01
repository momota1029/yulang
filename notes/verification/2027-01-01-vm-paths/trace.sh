#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
root=$(realpath "$1")
cpu=$2
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
tmp=$(mktemp -d "$root/trace.XXXXXXXX")
trap 'rm -r -- "$tmp"' EXIT
bin=$root/run-base
nm -SC "$bin" >"$tmp/symbols"
grep -F '::machine::Machine<false>>::run::<' "$tmp/symbols" >&2
printf 'case\tir\texe_ir\trun_ir\thelper_ir\tlines64\trun_lines64\tcombined_lines64\ti1miss\tconditional_miss\tindirect_miss\n'
for key in cases/init paths/offset paths/border paths/resume paths/pair control/concat control/knapsack control/wordcount control/bfs repeated/fold;do
    src=$root/../inputs/$key
    printf '%s\nrun\nend\n' "$src" | timeout 100 taskset -c "$cpu" valgrind --quiet --tool=callgrind \
        --cache-sim=yes --branch-sim=yes --I1=32768,8,64 --D1=32768,8,64 --LL=8388608,16,64 \
        --compress-strings=no --compress-pos=no --dump-instr=yes --collect-atstart=no \
        --toggle-collect='*::Program>::invoke' --callgrind-out-file="$tmp/count" "$bin" >"$tmp/out"
    grep -qx $'case\tregisters' "$tmp/out"
    sed -n '3p' "$tmp/out" >"$tmp/answer"
    if [[ $key == control/* ]];then
        python3 -B - "$here" "${key##*/}" "$tmp/answer" <<'PY'
import sys,csv
from pathlib import Path
with (Path(sys.argv[1]).resolve().parent/"2026-12-30-ssa/daily.csv").open() as f:
    expected = {row["result"] for row in csv.DictReader(f) if row["case"]==sys.argv[2] and row["engine"]=="base"}
assert expected == {Path(sys.argv[3]).read_text().strip().split("\t")[2]}
PY
    else
        cmp "$src.out" <(cut -f3 "$tmp/answer")
    fi
    printf '%s\t' "${key#*/}"
    python3 -B "$here/trace.py" "$tmp/count" "${@:3}"
done

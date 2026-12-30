#!/usr/bin/env bash
# Call for base/plain first, then base/jit, new/plain and new/jit.
set -euo pipefail
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
here=$(realpath "$(dirname "$0")")
affine=$here/../2026-12-30-affine-handlers
d=$1
label=$2
mode=$3
bin=$4
flags=()
if [[ $label == new ]]; then flags=(--cfg measured); fi
bash "$here/link.sh" "$bin" "$d/bench-$label-$mode" "${flags[@]}"
if [[ $label == new ]]; then
    bash "$affine/link.sh" "$bin" "$d/paths-$mode" --cfg trial
    "$d/paths-$mode" --check "$d/edges/"*.yu "$d/timed/"*.yu >"$d/paths-$mode.tsv"
    cmp "$affine/paths-$mode.tsv" "$d/paths-$mode.tsv"
    bash "$here/../2026-12-29-word-counts/link.sh" "$here/coverage.rs" "$bin" "$d/coverage-$mode"
    "$d/coverage-$mode" "$d/matrix/"*.yu >"$d/matrix-coverage-$mode.tsv"
    key=$mode
elif [[ $mode == plain ]]; then
    key=base
else
    key=before
fi
bash "$affine/validate.sh" "$d" "$key" "$bin"
"$d/verify-$key/check-$key" "$d/matrix/"*.yu >"$d/check-matrix-$key.tsv"
cmp <(cut -f1,7 "$d/check-matrix-base.tsv") <(cut -f1,7 "$d/check-matrix-$key.tsv")
for path in "$d/matrix/"*.yu; do
    "$bin/yuami" run --depth 65536 "$path" | cmp - "${path%.yu}.out"
done
src=${EVIDENCE:-$HOME/yulang-evidence-20261230}
if [[ -d "$d/control" && -e "$src/yuami.rs" ]]; then
    (cd "$src" && LIB="$bin" BIN="$d" bash build.sh yuami "run-$key")
fi

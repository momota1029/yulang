#!/usr/bin/env bash
set -euo pipefail
[[ $# = 4 ]]
here=$(cd "$(dirname "$0")" && pwd)
lean=$(realpath "$1")
authored=$(realpath "$2")
declared=$(realpath "$3")
out=$(realpath -m "$4")
mkdir -p "$out"
test -z "$(find "$out" -mindepth 1 -maxdepth 1 -print -quit)"
row="$authored/row/counts/incremental/previous/maximum/anchor/prior/op/flow/objects"
layers=$(find "$authored/fit" -type f -name '*.olean' -printf '%h\n' | sort -u | paste -sd:)
export LEAN_PATH="$out:$declared/objects:$authored/objects:$authored/combined:$layers:$row"
flags=(--root="$here" -j 1 --trust=0 -DwarningAsError=true)
"$lean" "${flags[@]}" -o "$out/Visibility672.olean" "$here/Visibility672.lean"
"$lean" "${flags[@]}" --run "$here/VisibilityRuntime672.lean" "$here/fixtures"

#!/usr/bin/env bash
set -euo pipefail
[[ $# = 6 ]]
here=$(cd "$(dirname "$0")" && pwd)
lean=$(realpath "$1")
authored=$(realpath "$2")
declared=$(realpath "$3")
archive=$(realpath "$4")
bundle=$(realpath "$5")
out=$(realpath -m "$6")
mkdir -p "$out"
test -z "$(find "$out" -mindepth 1 -maxdepth 1 -print -quit)"
test -s "$bundle/BundleOperation672.olean"
test -s "$archive/combined/Yulang/GeneralDeclarativeI65I74SurfaceA2I131Loader648.olean"
row="$authored/row/counts/incremental/previous/maximum/anchor/prior/op/flow/objects"
layers=$(find "$authored/fit" -type f -name '*.olean' -printf '%h\n' | sort -u | paste -sd:)
export LEAN_PATH="$out:$bundle:$archive/combined:$declared/objects:$authored/objects:$authored/combined:$layers:$row"
flags=(--root="$here" -j 1 --trust=0 -DwarningAsError=true)
"$lean" "${flags[@]}" -o "$out/LoadedOperation672.olean" "$here/LoadedOperation672.lean"
"$lean" "${flags[@]}" --run "$here/LoadedOperationRuntime672.lean" "$here/fixtures"

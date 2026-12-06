#!/usr/bin/env bash
set -euo pipefail
[[ $# = 4 ]]
here=$(cd "$(dirname "$0")" && pwd)
lean=$(realpath "$1")
authored_base=$(realpath "$2")
declared_base=$(realpath "$3")
out=$(realpath -m "$4")
mkdir -p "$out"
test -z "$(find "$out" -mindepth 1 -maxdepth 1 -print -quit)"
row="$authored_base/row/counts/incremental/previous/maximum/anchor/prior/op/flow/objects"
layers=$(find "$authored_base/fit" -type f -name '*.olean' -printf '%h\n' | sort -u | paste -sd:)
export LEAN_PATH="$out:$declared_base/objects:$authored_base/objects:$authored_base/combined:$layers:$row"
flags=(--root="$here" -j 1 --trust=0 -DwarningAsError=true)
"$lean" "${flags[@]}" -o "$out/BundleOperation672.olean" "$here/BundleOperation672.lean"
"$lean" "${flags[@]}" --run "$here/BundleOperationRuntime672.lean" "$here/fixtures"

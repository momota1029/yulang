#!/usr/bin/env bash
set -euo pipefail
[[ $# = 5 ]]
here=$(cd "$(dirname "$0")" && pwd)
lean=$(realpath "$1")
join=$(realpath "$2")
fixtures=$(realpath "$3")
prior=$(realpath "$4")
out=$(realpath -m "$5")
mkdir -p "$out"
test -z "$(find "$out" -mindepth 1 -maxdepth 1 -print -quit)"
test -s "$prior/Demand672.olean"
while read -r sha p;do test "$(git hash-object -- "$fixtures/$p")" = "$sha";done < "$here/demand-fixtures.sha"
export LEAN_PATH="$out:$prior:$join/objects:$join/combined"
flags=(--root="$here" -j 1 --trust=0 -DwarningAsError=true)
"$lean" "${flags[@]}" -o "$out/BatchDemand672.olean" "$here/BatchDemand672.lean"
"$lean" "${flags[@]}" --run "$here/BatchDemandRuntime672.lean" "$fixtures"

#!/usr/bin/env bash
set -euo pipefail
[[ $# = 4 ]]
here=$(cd "$(dirname "$0")" && pwd)
lean=$(realpath "$1")
join=$(realpath "$2")
fixtures=$(realpath "$3")
out=$(realpath -m "$4")
mkdir -p "$out"
test -z "$(find "$out" -mindepth 1 -maxdepth 1 -print -quit)"
test -s "$join/objects/UnchangedNormal671.olean"
test -s "$join/combined/Yulang/GeneralDeclarativeI65I74SurfaceA2I136Goal651.olean"
test "$(wc -l < "$here/demand-fixtures.sha")" = 4
while read -r sha p;do test "$(git hash-object -- "$fixtures/$p")" = "$sha";done < "$here/demand-fixtures.sha"
export LEAN_PATH="$out:$join/objects:$join/combined"
flags=(--root="$here" -j 1 --trust=0 -DwarningAsError=true)
"$lean" "${flags[@]}" -o "$out/OrderedFaults672.olean" "$here/OrderedFaults672.lean"
"$lean" "${flags[@]}" --run "$here/OrderedFaultsRuntime672.lean" "$fixtures"

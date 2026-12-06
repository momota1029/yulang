#!/usr/bin/env bash
set -euo pipefail
[[ $# = 7 ]]
here=$(cd "$(dirname "$0")" && pwd)
lean=$(realpath "$1")
archive=$(realpath "$2")
proof=$(realpath "$3")
fixture=$(realpath "$4")
ordered=$(realpath "$5")
demand=$(realpath "$6")
out=$(realpath -m "$7")
mkdir -p "$out"
test -z "$(find "$out" -mindepth 1 -maxdepth 1 -print -quit)"
test -s "$proof/combined/Yulang/GeneralDeclarativeI65I74SurfaceA2I133Proof650.olean"
while read -r sha p; do test "$(git hash-object -- "$fixture/$p")" = "$sha"; done < "$here/demand-fixtures.sha"
export LEAN_PATH="$out:$ordered:$demand:$archive/objects:$proof/combined:$archive/combined"
flags=(--root="$here" -j 1 --trust=0 -DwarningAsError=true)
"$lean" "${flags[@]}" -o "$out/OrderedNativeBridge672.olean" "$here/OrderedNativeBridge672.lean"
"$lean" "${flags[@]}" --run "$here/OrderedNativeBridgeRuntime672.lean" "$fixture"

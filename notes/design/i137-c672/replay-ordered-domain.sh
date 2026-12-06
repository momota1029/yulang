#!/usr/bin/env bash
set -euo pipefail
[[ $# = 9 ]]
here=$(cd "$(dirname "$0")" && pwd)
lean=$(realpath "$1")
archive=$(realpath "$2")
proof=$(realpath "$3")
archiveDomain=$(realpath "$4")
fixture=$(realpath "$5")
ordered=$(realpath "$6")
demand=$(realpath "$7")
bridge=$(realpath "$8")
out=$(realpath -m "$9")
mkdir -p "$out"
test -z "$(find "$out" -mindepth 1 -maxdepth 1 -print -quit)"
test -s "$archiveDomain/objects/ArchivedDomain671.olean"
test -s "$bridge/OrderedNativeBridge672.olean"
while read -r sha p; do test "$(git hash-object -- "$fixture/$p")" = "$sha"; done < "$here/demand-fixtures.sha"
export LEAN_PATH="$out:$bridge:$ordered:$demand:$archiveDomain/objects:$archive/objects:$proof/combined:$archive/combined"
flags=(--root="$here" -j 1 --trust=0 -DwarningAsError=true)
"$lean" "${flags[@]}" -o "$out/OrderedAuthoredDomain672.olean" "$here/OrderedAuthoredDomain672.lean"
"$lean" "${flags[@]}" --run "$here/OrderedAuthoredDomainRuntime672.lean" "$fixture"

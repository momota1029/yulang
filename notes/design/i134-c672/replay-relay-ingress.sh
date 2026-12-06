#!/usr/bin/env bash
set -euo pipefail
[[ $# = 12 ]]
here=$(cd "$(dirname "$0")" && pwd)
lean=$(realpath "$1")
authored=$(realpath "$2")
declared=$(realpath "$3")
archive=$(realpath "$4")
bundle=$(realpath "$5")
loaded=$(realpath "$6")
visibility=$(realpath "$7")
marked=$(realpath "$8")
binding=$(realpath "$9")
sourceRow=$(realpath "${10}")
header=$(realpath "${11}")
out=$(realpath -m "${12}")
mkdir -p "$out"
test -z "$(find "$out" -mindepth 1 -maxdepth 1 -print -quit)"
test -s "$binding/CanonicalBinding672.olean"
test -s "$visibility/Visibility672.olean"
row="$authored/row/counts/incremental/previous/maximum/anchor/prior/op/flow/objects"
layers=$(find "$authored/fit" -type f -name '*.olean' -printf '%h\n' | sort -u | paste -sd:)
export LEAN_PATH="$out:$header:$sourceRow:$binding:$marked:$loaded:$bundle:$visibility:$archive/combined:$declared/objects:$authored/objects:$authored/combined:$layers:$row"
flags=(--root="$here" -j 1 --trust=0 -DwarningAsError=true)
for name in RelayInitializer672 RelayIngress672; do
  "$lean" "${flags[@]}" -o "$out/$name.olean" "$here/$name.lean"
done
"$lean" "${flags[@]}" --run "$here/RelayIngressRuntime672.lean" "$here/fixtures"

#!/usr/bin/env bash
set -euo pipefail
[[ $# = 5 ]]
here=$(cd "$(dirname "$0")" && pwd)
lean=$(realpath "$1")
join=$(realpath "$2")
demand=$(realpath "$3")
batch=$(realpath "$4")
out=$(realpath -m "$5")
mkdir -p "$out"
test -z "$(find "$out" -mindepth 1 -maxdepth 1 -print -quit)"
test -s "$demand/Demand672.olean"
test -s "$batch/BatchDemand672.olean"
export LEAN_PATH="$out:$batch:$demand:$join/objects:$join/combined"
flags=(--root="$here" -j 1 --trust=0 -DwarningAsError=true)
"$lean" "${flags[@]}" -o "$out/QueryPartition672.olean" "$here/QueryPartition672.lean"
"$lean" "${flags[@]}" --run "$here/QueryPartitionRuntime672.lean"

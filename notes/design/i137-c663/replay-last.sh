#!/usr/bin/env bash
set -euo pipefail
# CHECKOUT LEAN_BINARY VERIFIED_C663_OUT VERIFIED_I134_OUT VERIFIED_I134_BASE
[[ $# == 5 ]]
repo=$(realpath "$1")
lean=$(realpath "$2")
core=$(realpath "$3")
i134=$(realpath "$4")
base=$(realpath "$5")
here="$repo/notes/design/i137-c663"
other="$repo/notes/design/i134-c663"
"$lean" --version | grep -F 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
flags=(-j 1 --trust=0 -DwarningAsError=true)
export LEAN_PATH="$core/objects"
timeout 60s "$lean" "${flags[@]}" --root="$here" "$here/NormalEntry663.lean"
out=$(mktemp -d)
trap 'rm -r "$out"' EXIT
export LEAN_PATH="$out:$i134:$base"
timeout 65s "$lean" "${flags[@]}" --root="$other" -o "$out/AllocationLaw663.olean" "$other/AllocationLaw663.lean"
timeout 65s "$lean" "${flags[@]}" --root="$other" "$other/LabelExact663.lean"

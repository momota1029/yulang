#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
lean=$(realpath "${1:?pass Lean 4.35.0 binary}")
out=$(realpath -m "${2:?pass empty output directory}")
mkdir -p "$out"
export LEAN_PATH="$out"
flags=(--root="$src" -j 1 --trust=0 -DwarningAsError=true)
"$lean" "${flags[@]}" -o "$out/SharedRecovery672.olean" "$src/SharedRecovery672.lean"
"$lean" "${flags[@]}" --run "$src/SharedRecoveryRuntime672.lean"

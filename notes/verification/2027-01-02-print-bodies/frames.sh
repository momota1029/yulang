#!/usr/bin/env bash
# Compile outside the timed region, alongside each finished distribution.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
dir=$(realpath "$1")/release
libs=()
for path in "$dir"/deps "$dir"/build/*/*/out; do
    if [[ -d $path ]]; then libs+=(-L "dependency=$path"); fi
done
readarray -t core < <(find "$dir" -name 'libyu_core-*.rlib')
test "${#core[@]}" -eq 1
rustc --edition 2024 -C opt-level=3 "${libs[@]}" --extern "yu_core=${core[0]}" "$here/frames.rs" -o "$2"

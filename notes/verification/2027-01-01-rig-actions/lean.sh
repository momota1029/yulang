#!/usr/bin/env bash
# Run with the repository toolchain. No generated files in the source tree.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
work=$(mktemp -d)
trap 'rm -r -- "$work"' EXIT
trap 'exit 1' HUP INT TERM
cd "$here/../../../lean"
export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
check() {
    lean --trust=0 -DwarningAsError=true --root="$(dirname "$1")" -o "$work/$(basename "$1" .lean).olean" "$1"
}
check "$here/Rig.lean"
check "$here/Recover.lean"
check "$here/../2027-01-01-tropical-folds/Tropical.lean"
check "$here/TropicalAction.lean"

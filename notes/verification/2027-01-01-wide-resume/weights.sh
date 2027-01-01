#!/usr/bin/env bash
# Compile the previous binomial identities in a temporary import directory.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
prev=$here/../2027-01-01-recurrence-batches
temp=$(mktemp -d)
trap 'rm -r -- "$temp"' EXIT
cd "$here/../../../lean"
lean --trust=0 -DwarningAsError=true --root="$prev" -o "$temp/Series.olean" "$prev/Series.lean"
LEAN_PATH="$temp" lean --trust=0 -DwarningAsError=true "$here/Weights.lean"

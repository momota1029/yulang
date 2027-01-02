#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
tmp=$(mktemp --suffix=.lean)
trap 'rm -f -- "$tmp"' EXIT
cat "$here/../2027-01-02-selection-demand/Joins.lean" "$here/Frames.lean" > "$tmp"
cd "$here/../../../lean"
lake env lean --trust=0 -DwarningAsError=true "$tmp"

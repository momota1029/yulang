#!/usr/bin/env bash
# Do this separately from CLI timing. The example loads all six records.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
out=$(realpath "$1")
tmp=$(mktemp -d "$out/inspect.XXXXXXXX")
trap 'rm -r -- "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
for stage in base new; do
    timeout 65 gdb -nx -q -batch -iex 'set auto-load off' -x "$here/inventory.py" \
        --args "$out/headers-$stage" "$tmp/$stage.headers" > "$out/inventory-$stage.log" 2>&1
    grep -q 'exited normally' "$out/inventory-$stage.log"
done

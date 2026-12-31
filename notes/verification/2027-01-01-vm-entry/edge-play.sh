#!/usr/bin/env bash
# Reuse the checked Wasm runner from dense-requests/wasm.sh.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
d=$(realpath "$1")
extra=$(mktemp -d "$d/edges.XXXXXXXX")
ln -s "$d/wasm" "$extra/wasm"
python3 -B "$here/edges.py" "$extra/compare"
sed -e 's/assert.equal(dense, 13)/assert.equal(dense, 0)/' \
    -e 's/assert.equal(files.length, 54)/assert.equal(files.length, 72)/' \
    "$here/../2026-12-31-dense-requests/play.cjs" >"$extra/play.cjs"
node "$extra/play.cjs" "$extra"

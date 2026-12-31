#!/usr/bin/env bash
# Reuse the Wasm bindings from dense-requests/wasm.sh.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
d=$(realpath "$1")
extra=$(mktemp -d "$d/streams.XXXXXXXX")
ln -s "$d/wasm" "$extra/wasm"
python3 -B "$here/streams.py" prepare "$extra"
ln -s "$extra/streams" "$extra/compare"
sed -e 's/assert.equal(dense, 13)/assert.equal(dense, 0)/' \
    -e 's/assert.equal(files.length, 54)/assert.equal(files.length, 11)/' \
    "$here/../2026-12-31-dense-requests/play.cjs" >"$extra/play.cjs"
node "$extra/play.cjs" "$extra"

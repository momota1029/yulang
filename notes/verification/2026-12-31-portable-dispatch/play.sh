#!/usr/bin/env bash
# Use the output directory of dense-requests/wasm.sh.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
notes=$here/..
d=$(realpath "$1")
extra=$(mktemp -d "$d/dispatch.XXXXXXXX")
ln -s "$d/wasm" "$extra/wasm"
python3 -B "$notes/2026-12-31-short-entry/reentry.py" prepare "$extra/reentry"
python3 -B "$notes/2026-12-31-loop-memory/cases.py" prepare "$extra"
python3 -B "$notes/2026-12-31-ordered-stores/cases_multi.py" prepare "$extra"
python3 -B "$here/paths.py" prepare "$extra/paths"
ln -s "$extra/paths/cases" "$extra/compare"
sed -e 's/assert.equal(dense, 13)/assert.equal(dense, 0)/' \
    -e 's/assert.equal(files.length, 54)/assert.equal(files.length, 12)/' \
    "$notes/2026-12-31-dense-requests/play.cjs" >"$extra/play.cjs"
node "$extra/play.cjs" "$extra"

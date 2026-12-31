#!/usr/bin/env bash
# Pass the completed output directory of dense-requests/wasm.sh.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
d=$(realpath "$1")
extra=$(mktemp -d "$d/entry.XXXXXXXX")
ln -s "$d/wasm" "$extra/wasm"
python3 -B "$here/reentry.py" prepare "$extra"
mkdir "$extra/compare"
for f in "$extra/cases/"*.{yu,out}; do cp "$f" "$extra/compare/entry-${f##*/}"; done
mkdir "$extra/loops"
python3 -B "$here/../2026-12-31-loop-memory/cases.py" prepare "$extra/loops"
python3 -B "$here/../2026-12-31-ordered-stores/cases_multi.py" prepare "$extra/loops"
cp "$extra/loops/cases/"*.{yu,out} "$extra/compare/"
sed -e 's/assert.equal(dense, 13)/assert.equal(dense, 0)/' \
    -e 's/assert.equal(files.length, 54)/assert.equal(files.length, 31)/' \
    "$here/../2026-12-31-dense-requests/play.cjs" >"$extra/play.cjs"
node "$extra/play.cjs" "$extra"

#!/usr/bin/env bash
# Use the same bindings as the earlier dense-request checks.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
notes=$here/..
root=$(mktemp -d)
trap 'rm -r -- "$root"' EXIT
trap 'exit 1' HUP INT TERM
export PYTHONDONTWRITEBYTECODE=1
bash "$notes/2026-12-31-dense-requests/wasm.sh" "$root/web" "$root/target" >&2
mkdir "$root/extra"
ln -s "$root/web/wasm" "$root/extra/wasm"
python3 -B "$notes/2027-01-01-recurrence-batches/inputs.py" "$root/extra/compare"
for group in linear helper recursive; do
    python3 -B "$notes/2027-01-01-$group-resume/inputs.py" "$root/$group"
    cp "$root/$group/"* "$root/extra/compare/"
done
python3 -B "$notes/2027-01-01-matrix-powers/inputs.py" "$root"
python3 -B "$notes/2027-01-01-minimal-polynomials/inputs.py" "$root"
python3 -B "$notes/2027-01-01-wide-resume/inputs.py" "$root"
cp "$root/powers/"* "$root/extra/"*.{yu,out} "$root/wide/"* "$root/extra/compare/"
python3 -B "$notes/2027-01-01-repeated-resume/inputs.py" "$root/repeat"
python3 -B "$here/inputs.py" "$root/blocks"
for group in repeat blocks; do
    for file in "$root/$group/"*; do cp "$file" "$root/extra/compare/$group-${file##*/}"; done
done
sed -e 's/assert.equal(dense, 13)/assert.equal(dense, 0)/' \
    -e 's/assert.equal(files.length, 54)/assert.equal(files.length, 171)/' \
    "$root/web/play.cjs" >"$root/extra/check.cjs"
node "$root/extra/check.cjs" "$root/extra"

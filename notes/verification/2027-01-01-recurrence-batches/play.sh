#!/usr/bin/env bash
# Reuse the Wasm oracle on 40 earlier cases and 12 new recurrences.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
root=$(mktemp -d)
trap 'rm -r -- "$root"' EXIT
trap 'exit 1' HUP INT TERM
export PYTHONDONTWRITEBYTECODE=1
df -h "$root" >&2
bash "$here/../2026-12-31-dense-requests/wasm.sh" "$root/web" "$root/target" >&2
mkdir "$root/extra"
ln -s "$root/web/wasm" "$root/extra/wasm"
python3 -B "$here/inputs.py" "$root/extra/compare"
for group in linear helper recursive; do
    python3 -B "$here/../2027-01-01-$group-resume/inputs.py" "$root/$group"
    cp "$root/$group/"* "$root/extra/compare/"
done
sed -e 's/assert.equal(dense, 13)/assert.equal(dense, 0)/' \
    -e 's/assert.equal(files.length, 54)/assert.equal(files.length, 52)/' \
    "$root/web/play.cjs" > "$root/extra/check.cjs"
node "$root/extra/check.cjs" "$root/extra"

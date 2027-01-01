#!/usr/bin/env bash
# Use the existing Wasm oracle and add the 40 checked continuation examples.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
root=$(mktemp -d)
trap 'rm -r -- "$root"' EXIT
trap 'exit 1' HUP INT TERM
export PYTHONDONTWRITEBYTECODE=1
bash "$here/../2026-12-31-dense-requests/wasm.sh" "$root/web" "$root/target" >&2
mkdir "$root/extra"
ln -s "$root/web/wasm" "$root/extra/wasm"
python3 -B "$here/inputs.py" "$root/extra/compare"
python3 -B "$here/../2027-01-01-linear-resume/inputs.py" "$root/previous"
cp "$root/previous/"* "$root/extra/compare/"
python3 -B "$here/../2027-01-01-helper-resume/inputs.py" "$root/forwarded"
cp "$root/forwarded/"* "$root/extra/compare/"
sed -e 's/assert.equal(dense, 13)/assert.equal(dense, 0)/' \
    -e 's/assert.equal(files.length, 54)/assert.equal(files.length, 40)/' \
    "$root/web/play.cjs" > "$root/extra/check.cjs"
node "$root/extra/check.cjs" "$root/extra"

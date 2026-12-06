#!/usr/bin/env bash
set -euo pipefail
# bash run.sh EXACT_PARSER_CHECKOUT EXACT_C661_FIXTURES EMPTY_OUTPUT
[[ $# == 3 ]]
parser=$(realpath "$1")
old=$(realpath "$2")
here=$(cd "$(dirname "$0")" && pwd)
extra=$(realpath "$here/../fixtures")
mkdir -p "$3"
out=$(realpath "$3")
test -z "$(find "$out" -mindepth 1 -maxdepth 1 -print -quit)"
pin=5000431825d0f1bb0aac32d4f765054f8a57eaa2
test "$(git -C "$parser" rev-parse HEAD)" = "$pin"
test "$(git -C "$parser" rev-parse "$pin:crates")" = 46fd79f708469b731bd43a76e7e7fb74b92bab22
test "$(git -C "$parser" rev-parse "$pin:Cargo.lock")" = 41e3d443911bd760f75d7e06921d9cbca8304464
test -z "$(git -C "$parser" status --porcelain --untracked-files=all -- crates rules .cargo Cargo.toml Cargo.lock)"
while read -r sha path; do
  test "$(git hash-object -- "$old/${path##*/}")" = "$sha"
done < "$here/prior-fixtures.sha"
while read -r sha path; do
  test "$(git hash-object -- "$extra/$path")" = "$sha"
done < "$extra/fixtures.sha"
command -v cargo >/dev/null || { echo 'Cargo is not installed'; exit 127; }
command -v rustc >/dev/null || { echo 'rustc is not installed'; exit 127; }
rustc -Vv
cargo --version
mkdir "$out/src"
cp "$here/Owner662.rs" "$out/src/main.rs"
cp "$parser/Cargo.lock" "$out/Cargo.lock"
python3 - "$parser/crates/yu-syntax" "$out/Cargo.toml" <<'PY'
from pathlib import Path
from sys import argv
import json
Path(argv[2]).write_text(
    '[package]\nname = "source-owner-c662"\nversion = "0.0.0"\nedition = "2024"\n'
    '[dependencies]\nyu-syntax = { path = ' + json.dumps(argv[1]) + ' }\n'
)
PY
cd "$out"
export CARGO_TARGET_DIR="$out/target"
# Account for the extra disposable package but reject any different
# registry version, source or checksum before executing compiled code.
cargo metadata --offline --format-version 1 > "$out/metadata.json"
python3 - "$parser/Cargo.lock" "$out/Cargo.lock" <<'PY'
from pathlib import Path
from sys import argv
from tomllib import loads
def registry(path):
    return {(d['name'], d['version'], d['source'], d['checksum'])
            for d in loads(Path(path).read_text())['package']
            if d.get('source', '').startswith('registry+')}
upstream, actual = map(registry, argv[1:])
assert actual and actual <= upstream, actual - upstream
print(f"committed registry versions and checksums: {len(actual)} matched")
PY
cargo run --locked --offline -- "$old" "$extra"

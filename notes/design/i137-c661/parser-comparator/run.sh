#!/usr/bin/env bash
set -euo pipefail
# Follow-up, not an executed Rust certification in C661.
# bash run.sh PINNED_PARSER_CHECKOUT PINNED_FIXTURES NEW_SCRATCH
[[ $# == 3 ]]
parser=$(realpath "$1")
fixtures=$(realpath "$2")
mkdir -p "$3"
scratch=$(realpath "$3")
here=$(cd "$(dirname "$0")" && pwd)
[[ ! -e "$scratch/Cargo.toml" && ! -e "$scratch/src" ]]
pin=5000431825d0f1bb0aac32d4f765054f8a57eaa2
test "$(git -C "$parser" rev-parse HEAD)" = "$pin"
test -z "$(git -C "$parser" status --porcelain --untracked-files=all -- crates rules .cargo Cargo.toml Cargo.lock)"
test "$(git -C "$parser" rev-parse "$pin:crates")" = 46fd79f708469b731bd43a76e7e7fb74b92bab22
while read -r sha path; do
  test "$(git hash-object -- "$fixtures/${path##*/}")" = "$sha"
done < "$here/../fixtures.sha"
command -v cargo >/dev/null
command -v rustc >/dev/null
rustc --version
mkdir "$scratch/src"
cp "$here/Owner661.rs" "$scratch/src/main.rs"
python3 - "$parser/crates/yu-syntax" "$scratch/Cargo.toml" <<'PY'
from pathlib import Path
from sys import argv
import json
Path(argv[2]).write_text(
    '[package]\nname = "source-owner-c661"\nversion = "0.0.0"\nedition = "2024"\n'
    '[dependencies]\nyu-syntax = { path = ' + json.dumps(argv[1]) + ' }\n'
)
PY
# Preserve the committed registry choices where possible; generate/update
# only this throwaway workspace's lock, using the local Cargo cache.
cp "$parser/Cargo.lock" "$scratch/Cargo.lock"
cd "$scratch"
CARGO_TARGET_DIR="$scratch/target" cargo run --offline -- "$fixtures"

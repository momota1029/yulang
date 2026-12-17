#!/bin/sh
# Use the same compiler and flags for the original and generated passes.
set -eu
base=7a0ce1ec2c439bbd3241ea09e497a864b7db59a6
src=crates/yu-core/src/recursive/graph
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
git cat-file blob "$base" > "$tmp/original.rs"
mkdir "$tmp/generated"
cp "$src.rs" "$tmp/generated/mod.rs"
cp "$src"/*.rs "$tmp/generated/"
cp "$(dirname "$0")/partition.rs" "$tmp/"
rustc --edition 2024 -O -C codegen-units=1 "$tmp/partition.rs" -o "$tmp/partition"
"$tmp/partition"

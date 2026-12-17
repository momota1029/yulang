#!/bin/sh
# Run at the repository root. Uses the lockfile's versions and the same Rust source.
set -eu
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
cp Cargo.lock "$out/"
cat > "$out/Cargo.toml" <<EOF
[package]
name = "bench-cast"
version = "0.0.0"
edition = "2024"

[[bin]]
name = "bench-cast"
path = "$(realpath "$(dirname "$0")/binary64.rs")"

[dependencies]
num-bigint = "0.4.8"
num-rational = "0.4"
num-traits = "0.2"
num-integer = "0.1"
EOF
cargo run --quiet --offline --release --manifest-path "$out/Cargo.toml"

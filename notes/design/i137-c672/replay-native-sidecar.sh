#!/usr/bin/env bash
# Supplementary read-only environment/brand control; does not run Owner662.
set -euo pipefail
[[ $# = 2 ]] || { echo "usage: $0 <repo with original pins> <new output directory>" >&2; exit 64; }
here=$(cd "$(dirname "$0")" && pwd)
repo=$(realpath "$1")
out=$(realpath -m "$2")
mkdir -p "$out"
test -z "$(find "$out" -mindepth 1 -maxdepth 1 -print -quit)"
# Scope checking works on a Git tree with accessible objects, even without Rust.
python3 "$here/replay-rust-history.py" "$repo" | tee "$out/source-preflight.txt"
for tool in cargo rustc; do
  if ! command -v "$tool" >/dev/null; then
    printf 'UNAVAILABLE: %s is missing; no Rust was executed.\n' "$tool" | tee "$out/status.txt"
    exit 77
  fi
done
pin=5000431825d0f1bb0aac32d4f765054f8a57eaa2
tmp=$(mktemp -d "$out/work.XXXXXXXX")
trap 'rm -rf -- "$tmp"' EXIT
GIT_NO_LAZY_FETCH=1 git -C "$repo" archive "$pin" -- .cargo Cargo.toml Cargo.lock crates tools/xtask |
  tar -xf - -C "$tmp"
mkdir -p "$tmp/crates/yu-syntax/examples"
probe=environment_identity_672
test ! -e "$tmp/crates/yu-syntax/examples/$probe.rs"
cp -- "$here/EnvironmentIdentity672.rs" "$tmp/crates/yu-syntax/examples/$probe.rs"
( cargo --version; rustc --version --verbose; ) > "$out/versions.txt"
export CARGO_TARGET_DIR="$out/target" CARGO_TERM_COLOR=never
set +e
(cd "$tmp" && cargo run --offline --locked --package yu-syntax --example "$probe") 2>&1 | tee "$out/combined.log"
code=${PIPESTATUS[0]}
set -e
printf 'Cargo exit=%s\n' "$code" > "$out/status.txt"
exit "$code"

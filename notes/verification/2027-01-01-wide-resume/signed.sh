#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
out=$(realpath "$1")
tmp=$(mktemp -d)
trap 'rm -r -- "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$tmp/src"
program=crates/yu-core/src/effect/nominal/syntax/script/cps/program
cp -r "$program/series.rs" "$program/series" "$tmp/src/"
sample=$here/../2027-01-01-minimal-polynomials/sample.sh
sed -n '/^\[package\]/,/^TOML$/{ /^TOML$/!p; }' "$sample" >"$tmp/Cargo.toml"
sed -n '/^#!\[allow(dead_code)\]/,/^mod series;/p' "$sample" >"$tmp/src/lib.rs"
cat "$here/signed.rs" >>"$tmp/src/series/power/minimal/remainder.rs"
cd "$tmp"
export CARGO_TARGET_DIR="$tmp/target"
cargo test -j1 --lib --release --no-run --message-format=json >messages || {
    python3 -B -c 'import sys,json;[print(r["message"]["rendered"]) for r in map(json.loads,sys.stdin) if "message" in r]' <messages
    exit 1
}
bin=$(python3 -B -c 'import sys,json;print(next(v["executable"] for v in map(json.loads,sys.stdin) if v.get("executable")))' <messages)
test "$("$bin" --list | grep -c -E 'verify_signed|measure_signed')" = 2
"$bin" verify_signed
for cpu in "$2" "$3"; do
    time TABLE="$out/signed-$cpu.tsv" taskset -c "$cpu" "$bin" measure_signed
done

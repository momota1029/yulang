#!/bin/sh
# Compare the same graph in one executable. No generated sources in the checkout.
set -eu
cd "$(dirname "$0")/../../.."
base=${1:-267b2c4ebcba15c3b1fec850c08363c7481d349d}
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
src=crates/yu-core/src
project=$src/effect/nominal/syntax/script/rows/graph/project
git show "$base:$project.rs" > "$tmp/project.rs"
sed -n '/^fn collapse(/,/^}/p' "$tmp/project.rs" > "$tmp/before.rs"
test -s "$tmp/before.rs"
cp "$src/recursive/graph.rs" "$tmp/graph.rs"
cp -R "$project/sweep" "$project/sweep.rs" "$tmp/"
cp notes/verification/2026-12-18-scc-sweep/compare.rs "$tmp/"
rustc --edition=2024 -O "$tmp/compare.rs" -o "$tmp/compare"
"$tmp/compare"

#!/usr/bin/env bash
# Keep the type checker and the rest of the runtime at the same revision.
set -euo pipefail
d=$(realpath "$1")
notes=$(realpath "$(dirname "$0")/..")
src="$d/past/src"
mkdir -p "$src"
git archive 6d8a6e73cd | tar xf - -C "$src"
git diff --binary 6d8a6e73cd 1f74072ae9 -- crates/yu-core/src/effect/nominal/syntax/script/cps/program{,.rs} | git -C "$src" apply
export CARGO_TARGET_DIR=$d/past/target
(cd "$src" && cargo build --release --locked -p yu-core --lib -j4 --features syntax,pdf)
bash "$notes/2026-12-30-map-and-text/link.sh" "$CARGO_TARGET_DIR/release" "$d/plain/run-past"

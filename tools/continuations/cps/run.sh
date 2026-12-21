#!/bin/bash
set -eu
cd "$(dirname "$0")/../../.."
case "${1:-test}" in
  test) flags=(--test); name=cps-tests ;;
  bench) flags=(-O); name=cps-bench ;;
  *) echo 'usage: run.sh [test|bench]' >&2; exit 2 ;;
esac
export CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-target}
cargo build --locked --offline --release --features syntax -p yu-core --lib
lib="$CARGO_TARGET_DIR/release"
deps=(-L "dependency=$lib/deps")
for dir in "$lib"/build/*/*/out; do
    if test -d "$dir"; then deps+=(-L "dependency=$dir"); fi
done
rustc --edition=2024 -Dwarnings "${flags[@]}" "${deps[@]}" \
    --extern "yu_core=$lib/libyu_core.rlib" tools/continuations/cps/main.rs -o "$lib/$name"
exec "$lib/$name"

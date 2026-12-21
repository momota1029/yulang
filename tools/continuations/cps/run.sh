#!/bin/bash
set -eu
case "${1:-test}" in
  test) flags=(--test); name=cps-tests; if (( $# )); then shift; fi ;;
  bench|source-bench|boundary-bench|choice-bench|effect-bench|multi-bench|known-bench|direct-bench) flags=(-O); name=cps-bench ;;
  run) flags=(-O); name=cps-run
       if (( $# != 2 )); then echo 'usage: run.sh run FILE.yu' >&2; exit 2; fi
       if [[ $2 != /* ]]; then set -- run "$PWD/$2"; fi ;;
  *) echo 'usage: run.sh [test|bench|source-bench|boundary-bench|choice-bench|effect-bench|multi-bench|known-bench|direct-bench|run FILE.yu]' >&2; exit 2 ;;
esac
cd "$(dirname "$0")/../../.."
export CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-target}
cargo build --locked --offline --release --features cps-experiment -p yu-core --lib
lib="$CARGO_TARGET_DIR/release"
deps=(-L "dependency=$lib/deps")
for dir in "$lib"/build/*/*/out; do
    if test -d "$dir"; then deps+=(-L "dependency=$dir"); fi
done
rustc --edition=2024 -Dwarnings "${flags[@]}" "${deps[@]}" \
    --extern "yu_core=$lib/libyu_core.rlib" tools/continuations/cps/main.rs -o "$lib/$name"
exec "$lib/$name" "$@"

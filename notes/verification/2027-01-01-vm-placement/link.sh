#!/usr/bin/env bash
# Rebuild just the timing driver, optionally changing the final link.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
notes=$here/..
first=$notes/2026-12-31-first-traversal
warm=$notes/2026-12-30-map-and-text
root=$(realpath "$1")
label=$2
mode=$3
shift 3
bin=$root/target/release
args=()
shopt -s nullglob
for dir in "$bin"/build/*/*/out "$bin/deps"; do
    if [[ -d $dir ]]; then args+=(-L "dependency=$dir"); fi
done
for name in libc mimalloc; do
    hits=("$bin"/build/*/*/out/lib"$name"-*.rlib "$bin"/deps/lib"$name"-*.rlib)
    if [[ $name == mimalloc && -n ${MIMALLOC:-} ]]; then hits=("$MIMALLOC"); fi
    [[ ${#hits[@]} == 1 ]]
    args+=(--extern "$name=${hits[0]}")
done
args+=(--extern "yu_core=$bin/libyu_core.rlib")
src=$first/cold.rs
if [[ $mode == split ]]; then
    src=$root/split.rs
    sed -e "s|../../../crates/|$notes/../../crates/|" \
        -e '/let response = thread::Builder/i\        let response = if std::env::var_os("VM_DIRECT").is_some() { execute(\&line) } else {' \
        -e '/let response = thread::Builder/s/let response = //' \
        -e '/\.join()/,+1s/\.unwrap();/.unwrap() };/' "$first/cold.rs" >"$src"
fi
rustc --edition 2024 -O "$src" "${args[@]}" "$@" -o "$root/run-cold-$label"
if [[ $mode == both ]]; then
    rustc --edition 2024 -O "$warm/driver.rs" "${args[@]}" "$@" -o "$root/run-$label"
fi

#!/usr/bin/env bash
# After the Rust verification commands in README.md on this toolchain.
set -euo pipefail
: "${CARGO_TARGET_DIR:?Set the Rust verification target directory}"
ulimit -s 32768
export LC_ALL=C.UTF-8
job=$(mktemp -d "${TMPDIR:-/tmp}/yu-parse.XXXXXXXX")
trap 'rm -r -- "$job"' EXIT
python3 -B notes/verification/2026-12-31-syntax-walk/inputs.py "$job"
opts=()
for dir in "$CARGO_TARGET_DIR"/debug/build/*/*/out; do opts+=(-L "dependency=$dir"); done
for name in rowan chasa_recover reborrow_generic unicode_ident; do
    libs=("$CARGO_TARGET_DIR"/debug/build/*/*/out/lib"$name"-*.rlib)
    opts+=(--extern "$name=${libs[0]}")
done
for v in 64f279604f 9b69aad677; do
    mkdir "$job/$v"
    git archive "$v" -- crates/yu-syntax | tar -xf - -C "$job/$v"
    rustc --edition=2024 --crate-name yu_syntax --crate-type=rlib "$job/$v/crates/yu-syntax/src/lib.rs" "${opts[@]}" -o "$job/$v/libyu_syntax.rlib"
    rustc --edition=2024 notes/verification/2027-01-01-source-and-print/parse.rs "${opts[@]}" --extern "yu_syntax=$job/$v/libyu_syntax.rlib" -o "$job/$v/probe"
    timeout 90s "$job/$v/probe" 0 "$job"/{depth,probes}/*.yu > "$job/$v.txt"
done
cmp "$job/64f279604f.txt" "$job/9b69aad677.txt"

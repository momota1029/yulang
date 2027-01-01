#!/usr/bin/env bash
# Check the number of logical calls even when a back edge is batched.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
work=$(realpath "$1")
sed -e '/let shallow = r.shallow_resumes;/a\                eprintln!("{}\\t{}\\t{}",path.file_stem().unwrap().to_str().unwrap(),r.calls,r.tails);' \
    "$work/latest/probe.rs" >"$work/calls.rs"
for v in before latest; do
    old=$work/$v
    bash "$here/../2026-12-29-word-counts/link.sh" "$work/calls.rs" "$old/target/release" "$old/calls"
    "$old/calls" "$work/routes/"*.yu "$work/variants/"*.yu >"$old/selected.tsv" 2>"$old/calls.tsv"
    test "$(wc -l <"$old/calls.tsv")" -eq 98
done
cmp "$work/before/calls.tsv" "$work/latest/calls.tsv"
cp "$work/latest/calls.tsv" "$2/calls.tsv"

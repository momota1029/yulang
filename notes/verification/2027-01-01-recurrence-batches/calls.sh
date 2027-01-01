#!/usr/bin/env bash
# Compare logical calls on both sides of the optimization in JIT-enabled builds.
set -euo pipefail
ulimit -s 65536
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
here=$(realpath "$(dirname "$0")")
work=$(realpath "$1")
sed -e '/let shallow = r.shallow_resumes;/a\                eprintln!("{}\\t{}\\t{}",path.file_stem().unwrap().to_str().unwrap(),r.calls,r.tails);' \
    "$work/latest/probe.rs" >"$work/calls.rs"
for v in before latest; do
    build=$work/$v
    bash "$here/../2026-12-29-word-counts/link.sh" "$work/calls.rs" "$build/target/release" "$build/calls"
    "$build/calls" "$work/batches/"*.yu "$work/variants/"*.yu >"$build/selected.tsv" 2>"$build/calls.tsv"
    test "$(wc -l <"$build/calls.tsv")" -eq 265
done
cmp "$work/before/calls.tsv" "$work/latest/calls.tsv"
cp "$work/latest/calls.tsv" "$2/calls.tsv"
# Exercise every possible cutoff around the cross-function Invoke edges.
sed 's/for depth in \[0, 1, 2, 8, 65536\]/for depth in 0..=70/' \
    "$here/../2027-01-01-linear-resume/compare.rs" >"$work/depth.rs"
for v in before latest; do
    build=$work/$v
    bash "$here/../2026-12-29-word-counts/link.sh" "$work/depth.rs" "$build/target/release" "$build/depth"
    "$build/depth" "$work/variants/"w{150..167}.yu > "$build/depth.tsv"
    test "$(wc -l <"$build/depth.tsv")" -eq 1278
done
cmp "$work/before/depth.tsv" "$work/latest/depth.tsv"
awk -F '\t' 'BEGIN {OFS="\t";print "case","first_success"}
    $3 ~ /^Ok/ {if (!seen[$1]++) print $1,$2}
    $3 ~ /^Err/ && seen[$1] {exit 1}' "$work/latest/depth.tsv" > "$2/depth.tsv"
test "$(wc -l < "$2/depth.tsv")" -eq 19

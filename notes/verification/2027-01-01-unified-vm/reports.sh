#!/usr/bin/env bash
set -euo pipefail
ulimit -s 65536
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
here=$(realpath "$(dirname "$0")")
d=$(realpath "$1")
r=$d/$2
bash "$here/../2026-12-29-word-counts/link.sh" "$here/observe.rs" "$r/target/release" "$r/observe"
timeout 240 "$r/observe" "$d"/inputs/*/*.yu "$d"/{special,coverage}/*.yu >"$r/reports.tsv"
test "$(wc -l < "$r/reports.tsv")" -eq 815

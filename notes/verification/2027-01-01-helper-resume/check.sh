#!/usr/bin/env bash
set -euo pipefail
ulimit -s 65536
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off PYTHONDONTWRITEBYTECODE=1
here=$(realpath "$(dirname "$0")")
prev=$here/../2027-01-01-linear-resume
work=$(realpath "$1")
if [[ $2 == prepare ]]; then
    bash "$prev/compare.sh" "$work" prepare
    python3 -B "$prev/inputs.py" "$work/previous"
    python3 -B "$here/inputs.py" "$work/forwarded"
    mkdir "$work/cases"
    cp "$work"/{previous,forwarded}/* "$work/cases/"
    exit
fi
build=$work/$2
bin=$build/target/release
link=$here/../2026-12-29-word-counts/link.sh
# Both revisions export the counter introduced with direct resumptions.
sed -e '/#\[cfg(not(after))\]/,+1d' -e '/#\[cfg(after)\]/d' "$prev/probe.rs" >"$build/probe.rs"
bash "$link" "$build/probe.rs" "$bin" "$build/probe"
"$build/probe" "$work/cases/"*.yu >"$build/probe.tsv"
test "$(wc -l < "$build/probe.tsv")" -eq 28
bash "$here/../2027-01-01-vm-placement/link.sh" "$build" base both
bash "$link" "$prev/compare.rs" "$bin" "$build/check"
timeout 240 "$build/check" "$work"/inputs/*/*.yu "$work"/{special,coverage,cases}/*.yu >"$build/results.tsv"
test "$(wc -l < "$build/results.tsv")" -eq 950

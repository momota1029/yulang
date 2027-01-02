#!/usr/bin/env bash
set -euo pipefail
P=$1
dir=$(cd "$(dirname "$0")" && pwd)
python3 -B "$dir/fold.py" "$P/trace"
mkdir "$P/fold"
cd "$P/trace"
# Functional diagnostic only. Use the same release dependencies.
timeout 660 cargo rustc --release --locked -j6 -p yu-core --lib --features syntax -- -Copt-level=0 -Ccodegen-units=32
cd "$P/src"
python3 -B "$P/bench/compare.py" --link "$P/build/release" "$P/bench/fold"
YU_ORIGIN=trace YU_CUT_LOG=1 YU_BINDERS=extend YU_CUT=delta timeout 180 "$P/bench/fold" --check \
    >"$P/fold/check" 2>"$P/fold/extend.check.events"
cmp "$P/base.check" "$P/fold/check"
grep -E '^(cut|guard|case|done|skip)( |$)' "$P/fold/extend.check.events" >"$P/fold/decisions"
cmp "$P/extend.check.decisions" "$P/fold/decisions"
test "$(grep -cx 'fold-index 1' "$P/fold/extend.check.events")" = 12
python3 -B "$dir/collect.py" "$P/fold"
python3 -B "$dir/analyze.py" "$P/fold"
for f in origins paths events streams runs; do cmp "$P/$f.csv" "$P/fold/$f.csv"; done
cp "$P/fold/visits.csv" "$P/fold-visits.csv"

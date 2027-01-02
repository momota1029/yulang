#!/usr/bin/env bash
set -euo pipefail
P=$1
N=notes/verification
python3 -B "$N/2027-01-01-inference-reuse/allocation.py" "$P"
mkdir "$P/single"
cp "$P/bench/compare.py" "$P/single/"
python3 -B "$N/2027-01-02-inference-prefix/compare.py" flatten <"$P/bench/probe.rs" >"$P/single/probe.rs"
for bin in single alloc; do
    python3 -B "$P/$bin/compare.py" --link "$P/build/release" "$P/$bin/test"
done

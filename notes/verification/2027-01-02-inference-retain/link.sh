#!/usr/bin/env bash
# Link against the current release before the next build replaces the library.
set -euo pipefail
P=$1
version=$2
dir=$(cd "$(dirname "$0")" && pwd)
B=notes/verification/2027-01-02-inference-prefix
if [[ $version == before ]]; then
    python3 -B "$dir/counter.py" "$P"
    mkdir "$P/single"
    cp "$P/bench/compare.py" "$P/single/"
    python3 -B "$B/compare.py" flatten <"$P/bench/probe.rs" >"$P/single/probe.rs"
fi
for bin in counter alloc single; do
    python3 -B "$P/$bin/compare.py" --link "$P/build/release" "$P/$bin/$version"
done

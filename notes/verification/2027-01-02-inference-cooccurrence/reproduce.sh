#!/usr/bin/env bash
# Run from the repository root.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
rev=e53c651d37d3ebb39eaecb4bfb91368079ce7074
df -h "${TMPDIR:-/tmp}"
P=$(mktemp -d -t yu-cooccurrence-XXXXXXXX)
trap 'rm -r -- "$P"' EXIT
mkdir "$P/source"
git archive "$rev" | tar -C "$P/source" -xf -
export CARGO_TARGET_DIR="$P/build" CARGO_PROFILE_DEV_DEBUG=0 RUST_MIN_STACK=33554432
export LC_ALL=C.UTF-8 YUAMI_CACHE=off YULANG_CACHE=off
unset YUAMI_STANDARD_HEADERS
ulimit -s 32768
cd "$P/source"
python3 -B notes/verification/2026-12-31-main-inference/programs.py "$P/inputs"
source notes/verification/2027-01-01-inference-cold/paths.sh
files+=("$here/choose.yu" "$here/identity.yu" "$here/together.yu" "$here/apart.yu")
cp "$here/main.rs" crates/yu-core/examples/cooccurrence.rs
for mode in old new; do
    if [[ $mode == new ]]; then
        python3 -B "$here/instrument.py" "$P/source"
    fi
    cargo build -j6 --locked -p yu-core --features syntax --example cooccurrence
    timeout 180 "$CARGO_TARGET_DIR/debug/examples/cooccurrence" "${files[@]}" \
        >"$P/$mode" 2>"$P/$mode.log" || { tail -n 10 "$P/$mode.log" >&2; exit 1; }
done
cmp "$P/old" "$P/new"
python3 -B "$here/count.py" "$P/new.log" >"$P/counts.csv"
cmp "$P/counts.csv" "$here/counts.csv"
echo "All check results and counts agree."

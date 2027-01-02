#!/usr/bin/env bash
# Run from the repository root. Default exercises only Lean and the finite model.
set -euo pipefail
dir=$(cd "$(dirname "$0")" && pwd)
(cd lean && lean --trust=0 "$dir/Fusion.lean")
python3 -B "$dir/verify.py" | diff -u <(sed '/^Yuami common/,$d' "$dir/results.txt") -
case ${1:-model} in
    model) exit ;;
    original|observer|certificate) mode=$1 ;;
    *) echo "expected model, original, observer or certificate" >&2; exit 2 ;;
esac

scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
export CARGO_TARGET_DIR="$scratch/build" CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0
export RUST_MIN_STACK=33554432 YUAMI_CACHE=off YULANG_CACHE=off
unset YUAMI_STANDARD_HEADERS
ulimit -c 0
ulimit -s 32768
git archive 4292adfe822cbec4fdfcc536f24c1fda25dd31c0 | tar -xf - -C "$scratch"
cd "$scratch"
if [[ $mode != original ]]; then
    git apply "$dir/$mode.patch"
fi
timeout 520 cargo build --locked -j4 -p yu-core --features syntax --lib
cp notes/verification/2026-12-31-propagation/compare.py .
cp "$dir/oracle.rs" probe.rs
python3 -B compare.py --link "$CARGO_TARGET_DIR/debug" "$scratch/oracle"
check_queries() (
    ulimit -v 1800000
    python3 -B "$dir/verify.py" --oracle "$scratch/oracle" "$@"
)
check_queries | diff -u <(sed '1,/^Yuami common/d; /^Yuami reduced/,$d' "$dir/results.txt") -
if [[ $mode == original ]]; then
    check_queries --reduced --levels 0 5 | diff -u <(sed '1,/^Yuami reduced/d' "$dir/results.txt") -
elif [[ $mode == certificate ]]; then
    timeout 360 cargo test --locked -j3 -p yu-core --features syntax --lib -- \
        tuple_evidence_expires_before_mutation callback_free_records_remain_shared
fi

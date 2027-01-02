#!/usr/bin/env bash
# Run from the repository root. The model uses Lean and Python only.
set -euo pipefail
dir=$(cd "$(dirname "$0")" && pwd)
(cd lean && lean --trust=0 "$dir/Reach.lean")
python3 -B "$dir/verify.py" | diff -u "$dir/results.txt" -
case ${1:-model} in
    model) exit ;;
    sources|usage) mode=$1 ;;
    *) echo "expected model, sources or usage" >&2; exit 2 ;;
esac

P=$(mktemp -d)
trap 'rm -rf -- "$P"' EXIT
export CARGO_TARGET_DIR="$P/build" CARGO_PROFILE_DEV_DEBUG=0
export RUST_MIN_STACK=33554432 YUAMI_CACHE=off YULANG_CACHE=off YUAMI_WORKLOAD="$P/inputs"
unset YUAMI_STANDARD_HEADERS
ulimit -c 0
ulimit -s 32768
mkdir "$P/src" "$P/probe"
git archive 9b5309cf599e7440d54b1a125b26e44cf4238c89 | tar -xf - -C "$P/src"
cd "$P/src"
N=notes/verification
if [[ $mode == usage ]]; then
    git apply "$dir/usage.patch"
    cp "$dir/probe.rs" "$P/probe/probe.rs"
else
    cp "$N/2027-01-02-inference-rethink/oracle.rs" "$P/probe/probe.rs"
fi
timeout 540 cargo build --locked -j4 -p yu-core --features syntax --lib
cp "$N/2026-12-31-propagation/compare.py" "$P/probe/"
python3 -B "$P/probe/compare.py" --link "$P/build/debug" "$P/check"

if [[ $mode == usage ]]; then
    python3 -B "$N/2026-12-31-main-inference/programs.py" "$P/inputs"
    source "$N/2027-01-01-inference-cold/paths.sh"
    {
        sed -n '796,802p' lib/std/yumark/typeset.yu
        echo 'our left x = cm_subarray(x).0'
        echo 'our right x = cm_subarray(x).1'
    } > "$P/font.yu"
    cp "$dir/triangle.yu" "$P/tri.yu"
    timeout 150 "$P/check" "${files[@]}" "$P/font.yu" "$P/tri.yu" 2>"$P/trace" ||
        { tail -20 "$P/trace" >&2; exit 1; }
    python3 -B "$dir/count.py" < "$P/trace" | diff -u "$dir/counts.csv" -
else
    args=(-L "dependency=$P/build/debug/deps")
    for d in "$P/build/debug"/build/*/*/out; do
        args+=(-L dependency="$d" -L native="$d")
    done
    for lib in "$P/build/debug"/build/yu-syntax/*/out/libyu_syntax-*.rlib; do
        if rustc --edition 2024 "${args[@]}" --extern yu_syntax="$lib" "$dir/cst.rs" -o "$P/cst"; then
            break
        fi
    done
    test -x "$P/cst"
    python3 -B "$dir/sources.py" "$P/cst" "$P/check" | diff -u "$dir/sources.txt" -
    python3 -B "$dir/verify.py" "$P/check" | diff -u "$dir/oracle.txt" -
fi

#!/usr/bin/env bash
# Run from the repository root on Linux. First argument is a logical CPU.
set -euo pipefail
v="$(cd "$(dirname "$0")" && pwd)"
cpu=${1:?logical CPU}
cache=${XDG_CACHE_HOME:-$HOME/.cache}
mkdir -p "$cache"
scratch=$(mktemp -d "$cache/yu-chain.XXXXXXXX")
trap 'rm -r -- "$scratch"' EXIT
export CARGO_TARGET_DIR="$scratch/target" CARGO_BUILD_JOBS=4
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0 YUAMI_CACHE=off
for variant in old new; do
    tree="$scratch/$variant"
    mkdir "$tree"
    git archive d4f8655837 | tar -C "$tree" -xf -
    if [[ "$variant" == new ]]; then
        git diff c11872a0d8 db3ba4db88 -- crates | (cd "$tree" && git apply -)
    fi
    (
        cd "$tree"
        python3 "$v/count.py"
        cargo build --locked -p yu-core --features syntax,pdf --bin yuami
        cp "$CARGO_TARGET_DIR/debug/yuami" "$scratch/$variant-meter"
        # The two source trees can have overlapping file timestamps.
        if [[ "$variant" == old ]]; then
            cargo clean -p yu-core --target-dir "$CARGO_TARGET_DIR"
        fi
    )
    rm -r -- "$tree"
done
taskset -c "$cpu" python3 "$v/pairs.py" "$scratch/old-meter" "$scratch/new-meter"

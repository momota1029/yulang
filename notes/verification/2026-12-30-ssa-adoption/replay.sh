#!/usr/bin/env bash
# From the repository root, on Linux. Tool versions and optional inputs in protocol.md.
set -euo pipefail
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
here=$(realpath "$(dirname "$0")")
mkdir "${1:?new directory}"
d=$(realpath "$1")
cpu=${2:-6}
base=3352459dd0
impl=24ad7b6951
prior=$here/../2026-12-30-ssa
v2=${V2:-$HOME/.cache/yuami-bench-2026-12-30/v2}
bash "$here/../2026-12-30-ssa-plan-reuse/inputs.sh" "$d"
bash "$here/cases.sh" "$d"
python3 -B "$here/boundary.py" "$d/boundary"
src=${EVIDENCE:-$HOME/yulang-evidence-20261230}
if [[ -d "$v2/ev" && -f "$src/yuami.rs" && -f "$src/build.sh" && -f "$src/timer.rs" ]]; then
    python3 -B "$prior/controls.py" "$d/control" inputs "$v2/ev"
fi
for name in base new prior; do
    tree=$base
    if [[ $name == prior ]]; then tree=ac2ac5e54e; fi
    mkdir "$d/$name"
    git archive "$tree" | tar xf - -C "$d/$name"
    if [[ $name == new ]]; then
        git diff --binary "$impl^" "$impl" -- crates/yu-core/src crates/yu-core/Cargo.toml |
            git -C "$d/new" apply --no-index
    elif [[ $name == prior ]]; then
        git diff --binary 7f972431a2^ 7f972431a2 -- crates/yu-core/src |
            git -C "$d/prior" apply --no-index
    fi
    for mode in plain jit; do
        features=syntax,pdf
        if [[ $mode == jit ]]; then features+=,jit; fi
        if [[ $name == prior ]]; then
            if [[ $mode == plain ]]; then continue; fi
            features+=,ssa
        fi
        dest="$d/build-$name-$mode"
        cargo build --release --locked --target-dir "$dest" \
            --manifest-path "$d/$name/Cargo.toml" -p yu-core --features "$features" --lib --bin yuami
        if [[ $name == prior ]]; then
            bash "$here/link.sh" "$dest/release" "$d/bench-prior" --cfg measured
        else
            bash "$here/verify.sh" "$d" "$name" "$mode" "$dest/release"
            if [[ $name == new ]]; then
                bash "$here/boundary.sh" "$d" "$mode" "$dest/release"
            elif [[ $mode == plain ]]; then
                "$d/verify-base/check-base" "$d/boundary/"*.yu >"$d/check-boundary.tsv"
            fi
        fi
    done
done
taskset -c "$cpu" python3 -B "$here/compare.py" "$d" >"$d/paired.csv"
python3 -B "$here/compare.py" "$d/paired.csv" >"$d/paired.txt"
if [[ -d "$d/control" ]]; then
    bash "$here/controls.sh" "$d" "$cpu"
    taskset -c "$cpu" python3 -B "$here/interleave.py" "$d" >"$d/interleave.csv"
    python3 -B "$here/interleave.py" "$d/interleave.csv" >"$d/interleave.txt"
    for mode in plain jit; do
        "$d/coverage-$mode" "$d/control/"*.yu >"$d/coverage-$mode.tsv"
    done
    cmp "$d/coverage-plain.tsv" "$d/coverage-jit.tsv"
    if command -v valgrind >/dev/null; then
        ln -s "$d/previous" "$d/selected"
        bash "$prior/instructions.sh" "$d" base="$d/build-base-plain/release" plain="$d/build-new-plain/release"
    fi
fi
cargo rustc --manifest-path "$d/new/Cargo.toml" --release --locked --target-dir "$d/play" \
    -p yu-playground --target wasm32-unknown-unknown --lib -- -C link-arg=-z -C link-arg=stack-size=16777216
bash "$here/wasm.sh" "$d/play" "$d"

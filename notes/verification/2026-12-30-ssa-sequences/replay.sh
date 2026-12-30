#!/usr/bin/env bash
# Run at repository root with a fresh directory on Linux.
set -euo pipefail
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
here=$(realpath "$(dirname "$0")")
prior=$here/../2026-12-30-ssa-adoption
mkdir "${1:?new output directory}"
d=$(realpath "$1")
cpu=${2:-6}
aux=${3:-4}
base=e69a7de56c
impl=a411ec6814
bash "$here/../2026-12-30-ssa-plan-reuse/inputs.sh" "$d"
bash "$prior/cases.sh" "$d"
python3 -B "$here/rivals.py" inputs "$d"
v2=${V2:-$HOME/.cache/yuami-bench-2026-12-30/v2}
src=${EVIDENCE:-$HOME/yulang-evidence-20261230}
if [[ -d "$v2/ev" && -f "$src/yuami.rs" && -f "$src/build.sh" && -f "$src/timer.rs" ]]; then
    python3 -B "$here/../2026-12-30-ssa/controls.py" "$d/control" inputs "$v2/ev"
fi
for name in base new; do
    mkdir "$d/$name"
    git archive "$base" | tar xf - -C "$d/$name"
    if [[ $name == new ]]; then
        git diff --binary "$impl^" "$impl" -- crates/yu-core/src |
            git -C "$d/new" apply --no-index
    fi
    for mode in plain jit; do
        features=syntax,pdf
        if [[ $mode == jit ]]; then features+=,jit; fi
        dest="$d/build-$name-$mode"
        cargo build --release --locked --target-dir "$dest" --manifest-path "$d/$name/Cargo.toml" \
            -p yu-core --features "$features" --lib --bin yuami
        bash "$prior/verify.sh" "$d" "$name" "$mode" "$dest/release"
        bash "$here/check.sh" "$d" "$name" "$mode" "$dest/release"
    done
done
taskset -c "$cpu" python3 -B "$here/measure.py" "$d" >"$d/paired.csv"
python3 -B "$here/measure.py" "$d/paired.csv" >"$d/paired.tsv"
taskset -c "$aux" python3 -B "$here/scaling.py" "$d" >"$d/scaling.csv"
python3 -B "$here/scaling.py" "$d/scaling.csv" >"$d/scaling.txt"
if [[ -d "$d/control" ]]; then
    for suffix in "" -2 -3 -4; do
        taskset -c "$cpu" python3 -B "$prior/interleave.py" "$d" >"$d/interleave$suffix.csv"
    done
    python3 -B "$here/daily.py" "$d" >"$d/daily.txt"
    if command -v valgrind >/dev/null && command -v callgrind_annotate >/dev/null; then
        taskset -c "$aux" bash "$here/instructions.sh" "$d" \
            base="$d/build-base-plain/release" plain="$d/build-new-plain/release"
    fi
fi
cargo rustc --manifest-path "$d/new/Cargo.toml" --release --locked --target-dir "$d/play" \
    -p yu-playground --target wasm32-unknown-unknown --lib -- -C link-arg=-z -C link-arg=stack-size=16777216
bash "$prior/wasm.sh" "$d/play" "$d" >"$d/play-prior.log"
mkdir "$d/extra"
ln -s "$d/small" "$d/extra/compare"
ln -s "$d/wasm" "$d/extra/wasm"
node "$prior/play.cjs" "$d/extra" >"$d/play-small.log"
mkdir "$d/large"
ln -s "$d/cases" "$d/large/compare"
ln -s "$d/wasm" "$d/large/wasm"
node "$prior/play.cjs" "$d/large" >"$d/play-large.log"

#!/usr/bin/env bash
# From the repository root, with a new output directory and one Linux CPU.
set -euo pipefail
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
here=$(realpath "$(dirname "$0")")
prev=$here/../2026-12-30-map-and-text
cpu=${2:-6}
base=0cffb9cfa7
impl=fb711e63d2
mkdir "${1:?new output directory}"
out=$(realpath "$1")
df -h "$out"
d=$(mktemp -d "$out/work.XXXXXXXX")
cleanup() {
    if [[ $d == "$out"/work.* && ! -L $d ]]; then rm -r -- "$d"; fi
    df -h "$out"
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM

python3 -B "$here/cases.py" "$d"
mkdir "$d/bench"
for file in "$d"/{compare,cases}/*.{yu,out}; do
    ln -s "$file" "$d/bench/"
done

export CARGO_TARGET_DIR="$d/target"
bin=$CARGO_TARGET_DIR/release
for mode in base jit; do
    src=$d/src-$mode
    mkdir "$src"
    git archive "$base" | tar xf - -C "$src"
    if [[ $mode == jit ]]; then
        git diff --binary "$impl^" "$impl" -- crates/yu-core/src |
            git -C "$src" apply --no-index
        cargo clean --release --locked -p yu-core --manifest-path "$src/Cargo.toml"
    fi
    cargo build --release --locked -j3 --manifest-path "$src/Cargo.toml" \
        -p yu-core --features syntax,pdf,jit --lib --bin yuami >"$out/build-$mode.log" 2>&1
    bash "$prev/link.sh" "$bin" "$d/run-$mode"
    bash "$prev/check.sh" "$d" "$mode" "$bin" >"$out/check-$mode.log" 2>&1
    bash notes/verification/2026-12-29-word-counts/link.sh "$here/probe.rs" "$bin" "$d/probe"
    taskset -c "$cpu" "$d/probe" "$d"/{compare,cases}/*.yu >"$out/probe-$mode.tsv"
done
cut -f1,7 "$d/result-jit.tsv" >"$out/outputs.tsv"
taskset -c "$cpu" python3 -B "$here/measure.py" "$d" >"$out/pairs.csv"
python3 -B "$here/measure.py" "$out/pairs.csv" >"$out/pairs.txt"
v2=${V2:-$HOME/.cache/yuami-bench-2026-12-30/v2}
if [[ -d "$v2/ev" ]]; then
    python3 -B "$here/../2026-12-30-ssa/controls.py" "$d/control" inputs "$v2/ev"
    daily=$here/../2026-12-31-recursive-code/measure.py
    taskset -c "$cpu" python3 -B "$daily" "$d" daily >"$out/daily.csv"
    python3 -B "$daily" "$out/daily.csv" >"$out/daily.txt"
fi
python3 -B "$here/summary.py" "$out" >"$out/summary.txt"
python3 -B notes/verification/2026-12-18-resumptions/run.py "$bin/yuami" --jobs 2 >"$out/resumptions.log"

if [[ ${PLAY:-0} == 1 ]]; then
    cargo rustc --manifest-path "$d/src-jit/Cargo.toml" --release --locked \
        -p yu-playground --target wasm32-unknown-unknown --lib -- -C link-arg=-z -C link-arg=stack-size=16777216
    wasm-bindgen --target nodejs --out-dir "$d/wasm" \
        "$CARGO_TARGET_DIR/wasm32-unknown-unknown/release/yu_playground.wasm"
    node "$prev/play.cjs" "$d" "$d" 15 >"$out/play.log"
fi

#!/usr/bin/env bash
# At repository root, give a fresh output directory and optionally two CPU numbers.
set -euo pipefail
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
here=$(realpath "$(dirname "$0")")
prev=$here/../2026-12-30-map-and-text
mkdir "${1:?new output directory}"
d=$(realpath "$1")
cpu=${2:-6}
aux=${3:-4}
base=603980c640
impl=eda7f37848
final=cc656d27d7
python3 -B "$here/prepare.py" "$d"

build_pair() {
    local label=$1 out=$2 rev=$3 mode key features dest
    mkdir "$d/$label"
    git archive "$base" | tar xf - -C "$d/$label"
    if [[ $label != base ]]; then
        git diff --binary "$impl^" "$rev" -- crates/yu-core/src |
            git -C "$d/$label" apply --no-index
    fi
    for mode in plain jit; do
        features=syntax,pdf
        key=$mode
        if [[ $mode == jit ]]; then features+=,jit; fi
        if [[ $label == base ]]; then
            key=base
            if [[ $mode == jit ]]; then key=before; fi
        fi
        dest="$d/build-$label-$mode"
        cargo build --release --locked --target-dir "$dest" --manifest-path "$d/$label/Cargo.toml" \
            -p yu-core --features "$features" --lib --bin yuami
        bash "$prev/check.sh" "$out" "$key" "$dest/release"
        bash "$prev/link.sh" "$dest/release" "$out/run-$key"
    done
}

playground() {
    local label=$1 out=$2
    cargo rustc --manifest-path "$d/$label/Cargo.toml" --release --locked --target-dir "$d/play" \
        -p yu-playground --target wasm32-unknown-unknown --lib -- -C link-arg=-z -C link-arg=stack-size=16777216
    wasm-bindgen --target nodejs --out-dir "$out/wasm" "$d/play/wasm32-unknown-unknown/release/yu_playground.wasm"
    node "$prev/play.cjs" "$out" "$out" 80 >"$out/play.log"
}

build_pair base "$d" "$base"
build_pair new "$d" "$impl"
old="$d/build-base-plain/release"
new="$d/build-new-plain/release"
bash "$here/controls.sh" "$d" "$cpu"
bash "$prev/time.sh" "$d" "$cpu" paired
bash "$here/short.sh" "$d" "$cpu"
python3 -B "$here/sizes.py" "$d"
bash "$prev/time.sh" "$d/sizes" "$cpu" paired
bash "$prev/time.sh" "$d" "$cpu" words "$old" "$new"
v2=${V2:-$HOME/.cache/yuami-bench-2026-12-30/v2}
if [[ -d "$v2/ev" ]]; then
    python3 -B "$here/../2026-12-30-ssa/controls.py" "$d/control" inputs "$v2/ev"
    bash "$prev/time.sh" "$d" "$cpu" daily
fi
if command -v valgrind >/dev/null && command -v callgrind_annotate >/dev/null; then
    taskset -c "$aux" bash "$here/instructions.sh" "$d" base="$old" plain="$new"
fi
playground new "$d"

mkdir "$d/end"
ln -s "$d"/{cases,compare,run-base,run-before,result-base.tsv,depth-base.tsv} "$d/end/"
build_pair final "$d/end" "$final"
cut -f1,7 "$d/end/result-plain.tsv" >"$d/outputs.tsv"
taskset -c "$cpu" python3 -B "$here/combined.py" "$d" >"$d/combined.csv"
python3 -B "$here/combined.py" "$d" "$d/combined.csv" >"$d/combined.txt"
if [[ -s "$d/instructions.tsv" ]]; then
    ln -s "$d"/base-*.out "$d/end/"
    taskset -c "$aux" bash "$here/instructions.sh" "$d/end" final="$d/build-final-plain/release"
    tail -n+2 "$d/end/instructions.tsv" >>"$d/instructions.tsv"
    if [[ -f "$d/control/bank.yu" ]]; then taskset -c "$aux" bash "$here/bank.sh" "$d"; fi
fi
playground final "$d/end"

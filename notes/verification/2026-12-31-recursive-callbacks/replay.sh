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
base=d8aaa359e4
impl=bace8dd3d6
python3 -B "$here/cases.py" "$d"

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
    node "$prev/play.cjs" "$out" "$out" 45 >"$out/play.log"
}

build_pair base "$d" "$base"
build_pair new "$d" "$impl"
old="$d/build-base-plain/release"
new="$d/build-new-plain/release"
cut -f1,7 "$d/result-plain.tsv" >"$d/outputs.tsv"
bash "$here/reference.sh" "$d" "$cpu"
bash "$prev/time.sh" "$d" "$cpu" paired
mkdir "$d/prior"
python3 -B "$here/../2026-12-31-tree-folds/prepare.py" "$d/prior"
dir=$d/short
mkdir -p "$dir/cases"
ln -s "$d"/run-{base,before,plain,jit} "$dir"
for path in "$d"/prior/compare/*.out; do
    if [[ $(basename "$path") != prior-* ]]; then
        ln -s "$path" "${path%.out}.yu" "$dir/cases/"
    fi
done
bash "$here/../2026-12-30-map-and-text/time.sh" "$dir" "$cpu" paired
v2=${V2:-$HOME/.cache/yuami-bench-2026-12-30/v2}
if [[ -d "$v2/ev" ]]; then
    python3 -B "$here/../2026-12-30-ssa/controls.py" "$d/control" inputs "$v2/ev"
    bash "$prev/time.sh" "$d" "$cpu" daily
fi
if command -v valgrind >/dev/null && command -v callgrind_annotate >/dev/null; then
    taskset -c "$aux" bash "$here/instructions.sh" "$d" base="$old" plain="$new"
    if [[ -f "$d/control/bank.yu" ]]; then
        taskset -c "$aux" bash "$here/check-daily.sh" "$d" "$d/build-base-jit/release" "$d/build-new-jit/release"
    fi
fi
playground new "$d"
python3 -B notes/verification/2026-12-18-resumptions/run.py "$new/yuami" --jobs 2 --out "$d/recursive-checked"

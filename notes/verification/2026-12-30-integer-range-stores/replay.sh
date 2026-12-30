#!/usr/bin/env bash
# At repository root with the same external benchmark programs as the architecture trials.
set -euo pipefail
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
here=$(realpath "$(dirname "$0")")
trial=$here/../2026-12-30-architecture-trials
src=$(realpath "${EVIDENCE:-$HOME/yulang-evidence-20261230}")
v2=${V2:-$HOME/.cache/yuami-bench-2026-12-30/v2}
mkdir "${1:?new directory}"
d=$(realpath "$1")
cpu=${2:-6}
bash "$here/versions.sh" "$d/src"
bash "$trial/inputs.sh" "$d/pre"
python3 -B "$trial/region/storage.py" "$d/views"
python3 -B "$here/rows.py" "$d/probe" inputs
cp "$src/diagnostics/edit_local.yu" "$d/"
cp "$src/algorithms/edit.yu" "$d/"
for k in edit edit_local; do echo '(326, 107841, 16902693)' >"$d/$k.out"; done
for label in base plain jit; do
    tree=after
    features=syntax,pdf
    if [[ $label == base ]]; then tree=base; fi
    if [[ $label == jit ]]; then features=syntax,pdf,jit; fi
    CARGO_TARGET_DIR="$d/$label" cargo build --locked --release \
        --manifest-path "$d/src/$tree/Cargo.toml" -p yu-core --features "$features" --lib --bin yuami
    bin=$d/$label/release
    (cd "$src" && LIB="$bin" BIN="$d" bash build.sh yuami "run-$label")
    bash "$trial/validate.sh" "$d/pre/all" "$d/check-$label" "$label=$bin"
    "$d/check-$label/check-$label" "$d/views/"*.yu >"$d/views-$label.tsv"
    cmp "$trial/region/storage.tsv" "$d/views-$label.tsv"
    bash notes/verification/2026-12-29-word-counts/link.sh \
        "$here/../2026-12-30-reuse-integers/count.rs" "$bin" "$d/$label-alloc"
    taskset -c "$cpu" "$d/$label-alloc" "$d"/probe/*.yu "$d/edit_local.yu" "$d/edit.yu" >"$d/$label-alloc.tsv"
done
(cd "$src" && LIB="$d/base/release" BIN="$d" bash build.sh algorithms)
cc -O3 "$src/algorithms/reference.c" -o "$d/algorithms-c"
run_case() {
    local label=$1 file=$2
    shift 2
    taskset -c "$cpu" python3 -B "$file" "$@" >"$d/$label.csv"
    python3 -B "$file" "$d/$label.csv" >"$d/$label.txt"
}
engines=(base="$d/run-base" plain="$d/run-plain" jit="$d/run-jit")
run_case edit "$trial/region/edit.py" "$src" "$d/edit" "${engines[@]}"
ln -s "$d/algorithms-c" "$d/edit/algorithms-c"
ln -s "$d/algorithms-rust" "$d/edit/algorithms-rust"
run_case compare "$trial/region/compare.py" "$src" "$d/edit" "$d/run-base" "$d/run-plain"
run_case rows "$here/rows.py" "$d/probe" "${engines[@]}"
run_case daily "$here/../2026-12-30-everyday/daily.py" "$v2" 6 all \
    base="$d/base/release/yuami" plain="$d/plain/release/yuami" jit="$d/jit/release/yuami"
CARGO_TARGET_DIR="$d/play" cargo rustc --release --locked --manifest-path "$d/src/after/Cargo.toml" \
    -p yu-playground --target wasm32-unknown-unknown --lib -- -C link-arg=-z -C link-arg=stack-size=16777216
wasm-bindgen --target nodejs --out-dir "$d/wasm" "$d/play/wasm32-unknown-unknown/release/yu_playground.wasm"
node "$here/play.cjs" "$d/wasm/yu_playground.js" "$d" "$trial/region/storage.tsv"
cpu=${3:-14}
run_case repeat "$here/../2026-12-30-everyday/daily.py" "$v2" 24 mods \
    base="$d/base/release/yuami" plain="$d/plain/release/yuami"
CARGO_TARGET_DIR="$d/before" cargo build --locked --release \
    --manifest-path "$d/src/base/Cargo.toml" -p yu-core --features syntax,pdf,jit --lib --bin yuami
(cd "$src" && LIB="$d/before/release" BIN="$d" bash build.sh yuami run-before)
engines=(base="$d/run-base" plain="$d/run-plain" before="$d/run-before" jit="$d/run-jit")
run_case edit4 "$trial/region/edit.py" "$src" "$d/edit4" "${engines[@]}"
run_case rows4 "$here/rows.py" "$d/probe" "${engines[@]}"
CARGO_TARGET_DIR="$d/same" cargo build --locked --release \
    --manifest-path "$d/src/base/Cargo.toml" -p yu-core --features syntax,pdf --lib --bin yuami
run_case alt "$here/../2026-12-30-everyday/daily.py" "$v2" 24 mods \
    base="$d/base/release/yuami" plain="$d/plain/release/yuami" same="$d/same/release/yuami"
for label in unroll unrolljit latest latestjit; do
    tree=${label%jit}
    features=syntax,pdf
    if [[ $label == *jit ]]; then features+=,jit; fi
    CARGO_TARGET_DIR="$d/$label" cargo build --locked --release \
        --manifest-path "$d/src/$tree/Cargo.toml" -p yu-core --features "$features" --lib --bin yuami
    bin=$d/$label/release
    (cd "$src" && LIB="$bin" BIN="$d" bash build.sh yuami "run-$label")
    bash "$trial/validate.sh" "$d/pre/all" "$d/check-$label" "$label=$bin"
    "$d/check-$label/check-$label" "$d/views/"*.yu >"$d/views-$label.tsv"
    cmp "$trial/region/storage.tsv" "$d/views-$label.tsv"
done
variants=(base="$d/base/release/yuami" plain="$d/plain/release/yuami" unroll="$d/unroll/release/yuami")
run_case four "$here/../2026-12-30-everyday/daily.py" "$v2" 24 mods "${variants[@]}"
cpu=${2:-6}
run_case core "$here/../2026-12-30-everyday/daily.py" "$v2" 24 mods "${variants[@]}"
bash "$here/folds.sh" "$d" base="$d/base/release" plain="$d/plain/release" \
    unroll="$d/unroll/release" >"$d/folds.tsv"
engines=()
bins=()
for k in base unroll before unrolljit latest latestjit; do
    engines+=("$k=$d/run-$k")
    bins+=("$k=$d/$k/release/yuami")
done
run_case finaledit "$trial/region/edit.py" "$src" "$d/finaledit" "${engines[@]}"
run_case finalrows "$here/rows.py" "$d/probe" "${engines[@]}"
run_case finalcompare "$trial/region/compare.py" "$src" "$d/edit" "$d/run-base" "$d/run-latest"
run_case finaldaily "$here/../2026-12-30-everyday/daily.py" "$v2" 6 all "${bins[@]}"
CARGO_TARGET_DIR="$d/play" cargo rustc --release --locked --manifest-path "$d/src/latest/Cargo.toml" \
    -p yu-playground --target wasm32-unknown-unknown --lib -- -C link-arg=-z -C link-arg=stack-size=16777216
wasm-bindgen --target nodejs --out-dir "$d/wasm" "$d/play/wasm32-unknown-unknown/release/yu_playground.wasm"
node "$here/play.cjs" "$d/wasm/yu_playground.js" "$d" "$trial/region/storage.tsv"

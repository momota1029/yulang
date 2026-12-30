#!/usr/bin/env bash
# At repository root. Full run needs the external inputs listed in README.md.
set -euo pipefail
export LC_ALL=C
ulimit -s 65536
here=$(realpath "$(dirname "$0")")
mkdir "${1:?new directory}"
d=$(realpath "$1")
v2=${V2:-$HOME/.cache/yuami-bench-2026-12-30/v2}
src=${EVIDENCE:-$HOME/yulang-evidence-20261230}
cpu=${2:-4}
other=${3:-6}
bash "$here/versions.sh" "$d/src"
bash "$here/inputs.sh" "$d/input"
build_version() {
    local name=$1 tree=$2 features=$3 profile=$4
    local args=()
    if [[ $profile == release ]]; then args+=(--release); fi
    CARGO_TARGET_DIR="$d/$name" cargo build --locked "${args[@]}" --manifest-path "$d/src/$tree/Cargo.toml" \
        -p yu-core --features "$features" --lib --bin yuami
}
base=$d/base/release
slice=$d/slice/release
counts=$d/counts/release
storage=$d/storage/release
jit=$d/jit/release
build_version base combined syntax,pdf release
build_version slice slice syntax,pdf release
build_version counts counts syntax,pdf release
build_version jit jit syntax,pdf,jit release
build_version storage storage syntax,pdf release
CARGO_TARGET_DIR="$d/map-tests" cargo test --locked --manifest-path "$d/src/counts/Cargo.toml" \
    -p yu-core --features syntax,pdf --lib -- ::ordered::update::tests::
bash "$here/validate.sh" "$d/input/all" "$d/checks" base="$base" slice="$slice" counts="$counts" jit="$jit" storage="$storage"
python3 -B "$here/region/storage.py" "$d/views"
for name in base storage; do
    "$d/checks/check-$name" "$d/views/"*.yu >"$d/views-$name.tsv"
    diff -u "$here/region/storage.tsv" "$d/views-$name.tsv"
    (cd "$src" && LIB="$d/$name/release" BIN="$d" bash build.sh yuami "edit-$name")
done
taskset -c "$other" python3 -B "$here/region/edit.py" "$src" "$d/edit" \
    base="$d/edit-base" storage="$d/edit-storage" >"$d/edit.csv"
python3 -B "$here/region/edit.py" "$d/edit.csv" >"$d/edit.txt"
src=$(realpath "$src")
(cd "$src" && LIB="$base" BIN="$d/edit" bash build.sh algorithms)
cc -O3 "$src/algorithms/reference.c" -o "$d/edit/algorithms-c"
taskset -c "$other" python3 -B "$here/region/compare.py" "$src" "$d/edit" \
    "$d/edit-base" "$d/edit-storage" >"$d/compare.csv"
python3 -B "$here/region/compare.py" "$d/compare.csv" >"$d/compare.txt"
measure_region() {
    local label=$1 n=$2 core=$3
    shift 3
    taskset -c "$core" python3 -B "$here/region/bench.py" "$d/$label" "$d/input/region" "$v2/ev/bfs.yu" \
        "$n" base="$base/yuami" slice="$slice/yuami" "$@" >"$d/$label.csv"
    python3 -B "$here/region/bench.py" "$d/$label.csv" >"$d/$label.txt"
}
measure_region paired 24 "$cpu"
measure_region mixed 12 "$other" jit="$jit/yuami"
taskset -c "$cpu" python3 -B "$here/map/words.py" "$d/words" 12 \
    base="$base/yuami" plain="$counts/yuami" >"$d/words.csv"
python3 -B "$here/map/words.py" "$d/words.csv" >"$d/words.txt"
daily=$here/../2026-12-30-everyday/daily.py
taskset -c "$cpu" python3 -B "$daily" "$v2" 12 all base="$base/yuami" slice="$slice/yuami" \
    counts="$counts/yuami" jit="$jit/yuami" >"$d/daily.csv"
python3 -B "$daily" "$d/daily.csv" >"$d/daily.txt"
bash "$here/count.sh" "$d/ir" "${4:-10}" "$d/paired" "$d/words" \
    base="$base" slice="$slice" counts="$counts" >"$d/ir.tsv"
for key in seen labels; do
    tree=combined
    if [[ $key == seen ]]; then tree=slice; fi
    cp -a --reflink=auto "$d/src/$tree" "$d/src/$key"
    if [[ $key == seen ]]; then
        file=$d/src/seen/crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/region.rs
        sed -i 's/let _ = plan.run(m, width);/let ok = plan.run(m, width).is_some(); eprintln!("hit\\t{pc}\\t{width}\\t{}\\t{}\\t{}\\t{ok}", plan.ops.len(), m.pc, m.regs.len()-m.base);/' "$file"
    else
        python3 -B "$here/print/label.py" "$d/src/$key"
    fi
    build_version "$key" "$key" syntax,pdf debug
done
bash "$here/region/entries.sh" "$d/seen/debug/yuami" "$d/input/region" "$v2/ev/bfs.yu" "$d/entries" >"$d/entries.tsv"
diff -u "$here/region/entries.tsv" "$d/entries.tsv"
bash "$here/print/replay.sh" "$d/pdf" "$base/yuami" "$d/labels/debug/yuami" "${4:-10}"

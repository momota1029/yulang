#!/usr/bin/env bash
# From the repository root, use an empty destination and one Linux CPU.
set -euo pipefail
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
here=$(realpath "$(dirname "$0")")
prior=$here/../2026-12-31-recursive-callbacks
prev=$here/../2026-12-30-map-and-text
mkdir "${1:?new output directory}"
d=$(realpath "$1")
cpu=${2:-6}
base=f0cd6af727
first=4b6bedcd0e
impl=cdb8b532da
probe=$here/probe.rs
if [[ ${FIRST:-0} == 1 ]]; then
    impl=$first
    probe=$here/first/probe.rs
fi
python3 -B "$prior/cases.py" "$d"
python3 -B "$here/stress.py" "$d/compare"
mkdir -p "$d/prior" "$d/short/cases"
python3 -B "$here/../2026-12-31-tree-folds/prepare.py" "$d/prior"
for path in "$d"/prior/compare/*.out; do
    if [[ $(basename "$path") != prior-* ]]; then
        ln -s "$path" "${path%.out}.yu" "$d/short/cases/"
    fi
done
v2=${V2:-$HOME/.cache/yuami-bench-2026-12-30/v2}
if [[ -d "$v2/ev" ]]; then
    python3 -B "$here/../2026-12-30-ssa/controls.py" "$d/control" inputs "$v2/ev"
fi

for key in base jit; do
    dir="$d/src-$key"
    mkdir "$dir"
    git archive "$base" | tar xf - -C "$dir"
    if [[ $key == jit ]]; then
        git diff --binary "$first^" "$impl" -- crates/yu-core/src |
            git -C "$dir" apply --no-index
    fi
    build="$d/build-$key"
    cargo build --release --locked --target-dir "$build" --manifest-path "$dir/Cargo.toml" \
        -p yu-core --features syntax,pdf,jit --lib --bin yuami
    bash "$prev/check.sh" "$d" "$key" "$build/release"
    bash "$prev/link.sh" "$build/release" "$d/run-$key"
done
cut -f1,7 "$d/result-jit.tsv" >"$d/outputs.tsv"
bash notes/verification/2026-12-29-word-counts/link.sh "$probe" "$d/build-jit/release" "$d/probe"
bash "$prior/reference.sh" "$d" "$cpu"
for suite in main stress short daily; do
    if [[ $suite == daily && ! -d "$d/control" ]]; then continue; fi
    taskset -c "$cpu" python3 -B "$here/measure.py" "$d" "$suite" >"$d/$suite.csv"
    python3 -B "$here/measure.py" "$d/$suite.csv" >"$d/$suite.txt"
done
taskset -c "$cpu" "$d/probe" "$d"/cases/*.yu "$d"/compare/hot-*.yu >"$d/probe.tsv"

cargo rustc --manifest-path "$d/src-jit/Cargo.toml" --release --locked --target-dir "$d/play" \
    -p yu-playground --target wasm32-unknown-unknown --lib -- -C link-arg=-z -C link-arg=stack-size=16777216
wasm-bindgen --target nodejs --out-dir "$d/wasm" "$d/play/wasm32-unknown-unknown/release/yu_playground.wasm"
node "$prev/play.cjs" "$d" "$d" 57 >"$d/play.log"
python3 -B notes/verification/2026-12-18-resumptions/run.py "$d/build-jit/release/yuami" --jobs 2 --out "$d/recursive-checked"
if [[ ${FIRST:-0} != 1 && -f "$d/control/bank.yu" ]] && command -v valgrind >/dev/null && command -v callgrind_annotate >/dev/null; then
    taskset -c "${3:-4}" bash "$here/bank.sh" "$d" "$d/build-base/release" "$d/build-jit/release"
fi

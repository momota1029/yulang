#!/usr/bin/env bash
# From the repository root, with a new output directory and one Linux CPU.
set -euo pipefail
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
here=$(realpath "$(dirname "$0")")
prior=$here/../2026-12-31-recursive-callbacks
prev=$here/../2026-12-30-map-and-text
cpu=${2:-6}
base=208531b80f
first=3734e73c3a
impl=b6b4e5641f
if [[ ${FIRST:-0} == 1 ]]; then impl=$first; fi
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

python3 -B "$prior/cases.py" "$d"
python3 -B "$here/../2026-12-31-recursive-code/stress.py" "$d/compare"
python3 -B "$here/cases.py" "$d/compare"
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

export CARGO_TARGET_DIR="$d/target"
bin=$CARGO_TARGET_DIR/release
for mode in base jit; do
    src=$d/src-$mode
    mkdir "$src"
    git archive "$base" | tar xf - -C "$src"
    if [[ $mode == jit ]]; then
        git diff --binary "$first^" "$impl" -- crates/yu-core/src |
            git -C "$src" apply --no-index
        cargo clean --release --locked -p yu-core --manifest-path "$src/Cargo.toml"
    fi
    cargo build --release --locked -j4 --manifest-path "$src/Cargo.toml" \
        -p yu-core --features syntax,pdf,jit --lib --bin yuami >"$out/build-$mode.log" 2>&1
    bash "$prev/link.sh" "$bin" "$d/run-$mode"
    bash "$prev/check.sh" "$d" "$mode" "$bin" >"$out/check-$mode.log" 2>&1
    if command -v valgrind >/dev/null; then
        bash notes/verification/2026-12-29-word-counts/link.sh "$here/reads.rs" "$bin" "$d/reads"
        taskset -c "$cpu" valgrind --quiet --tool=callgrind --callgrind-out-file="$d/reads.cg" \
            "$d/reads" "$d/compare/hot-twice.yu"
        python3 -B "$here/calls.py" "$d/reads.cg" >"$out/reads-$mode.txt"
        rm -- "$d/reads" "$d/reads.cg"
    fi
done
python3 -B notes/verification/2026-12-18-resumptions/run.py "$bin/yuami" --jobs 2 >"$out/resumptions.log"
cut -f1,7 "$d/result-jit.tsv" >"$out/outputs.tsv"
bash notes/verification/2026-12-29-word-counts/link.sh "$here/probe.rs" "$bin" "$d/probe"
taskset -c "$cpu" "$d/probe" "$d"/cases/*.yu "$d"/compare/{hot,view}-*.yu >"$out/probe.tsv"
bash "$prior/reference.sh" "$d" "$cpu"
cp "$d"/reference.{txt,tsv} "$out/"
for suite in main stress view short daily; do
    if [[ $suite == daily && ! -d $d/control ]]; then continue; fi
    taskset -c "$cpu" python3 -B "$here/measure.py" "$d" "$suite" >"$out/$suite.csv"
    python3 -B "$here/measure.py" "$out/$suite.csv" >"$out/$suite.txt"
done
if [[ ${PLAY:-0} == 1 ]]; then
    cargo rustc --manifest-path "$d/src-jit/Cargo.toml" --release --locked \
        -p yu-playground --target wasm32-unknown-unknown --lib -- -C link-arg=-z -C link-arg=stack-size=16777216
    wasm-bindgen --target nodejs --out-dir "$d/wasm" \
        "$CARGO_TARGET_DIR/wasm32-unknown-unknown/release/yu_playground.wasm"
    node "$prev/play.cjs" "$d" "$d" 65 >"$out/play.log"
fi

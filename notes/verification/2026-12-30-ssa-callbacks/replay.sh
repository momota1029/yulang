#!/usr/bin/env bash
# Run at repository root with a fresh directory on Linux.
set -euo pipefail
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
here=$(realpath "$(dirname "$0")")
previous=$here/../2026-12-30-ssa-sequences
prior=$here/../2026-12-30-ssa-adoption
mkdir "${1:?new output directory}"
d=$(realpath "$1")
cpu=${2:-6}
aux=${3:-4}
base=72a4fc1341
impl=60e353a176
bash "$here/../2026-12-30-ssa-plan-reuse/inputs.sh" "$d"
bash "$prior/cases.sh" "$d"
python3 -B "$previous/rivals.py" inputs "$d"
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
        bash "$previous/check.sh" "$d" "$name" "$mode" "$dest/release"
        bash "$here/check.sh" "$d" "$name" "$mode" "$dest/release"
    done
done
taskset -c "$cpu" python3 -B "$here/measure.py" "$d" >"$d/paired.csv"
python3 -B "$here/measure.py" "$d/paired.csv" >"$d/paired.tsv"
taskset -c "$cpu" python3 -B "$here/measure.py" "$d" --prior >"$d/prior.csv"
python3 -B "$here/measure.py" "$d/prior.csv" --prior >"$d/prior.tsv"
if [[ -d "$d/control" ]]; then
    for suffix in "" -2 -3 -4; do
        taskset -c "$cpu" python3 -B "$prior/interleave.py" "$d" >"$d/interleave$suffix.csv"
    done
    python3 -B "$previous/daily.py" "$d" >"$d/daily.txt"
    for suffix in "" -2; do
        taskset -c "$cpu" python3 -B "$here/stable.py" "$d" >"$d/stable$suffix.csv"
        python3 -B "$here/stable.py" "$d/stable$suffix.csv" >"$d/stable$suffix.txt"
    done
    taskset -c "$cpu" python3 -B "$here/everyday.py" "$d" >"$d/everyday.txt"
    for i in 1 2 3 4; do
        taskset -c "$cpu" python3 -B "$here/stable.py" "$d" --wordcount >"$d/words-$i.csv"
        python3 -B "$here/stable.py" "$d/words-$i.csv" --wordcount >"$d/words-$i.txt"
    done
    if command -v valgrind >/dev/null && command -v callgrind_annotate >/dev/null; then
        taskset -c "$aux" bash "$previous/instructions.sh" "$d" \
            base="$d/build-base-plain/release" plain="$d/build-new-plain/release"
        taskset -c "$aux" bash "$here/inspect.sh" "$d"
    fi
fi
cargo rustc --manifest-path "$d/new/Cargo.toml" --release --locked --target-dir "$d/play" \
    -p yu-playground --target wasm32-unknown-unknown --lib -- -C link-arg=-z -C link-arg=stack-size=16777216
bash "$prior/wasm.sh" "$d/play" "$d" >"$d/play-prior.log"
for name in small cases targets; do
    mkdir "$d/run-$name"
    ln -s "$d/$name" "$d/run-$name/compare"
    ln -s "$d/wasm" "$d/run-$name/wasm"
    node "$prior/play.cjs" "$d/run-$name" >"$d/play-$name.log"
done
ln -s "$d/wasm" "$d/extra/wasm"
node "$prior/play.cjs" "$d/extra" >"$d/play-extra.log"

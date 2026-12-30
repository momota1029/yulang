#!/usr/bin/env bash
# At repository root, give a fresh output directory and optionally two CPU numbers.
set -euo pipefail
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
here=$(realpath "$(dirname "$0")")
mkdir "${1:?new output directory}"
d=$(realpath "$1")
cpu=${2:-6}
aux=${3:-4}
base=6085a8473f
impl=dbcb5cdde0
python3 -B "$here/prepare.py" "$d"
for label in base new; do
    mkdir "$d/$label"
    git archive "$base" | tar xf - -C "$d/$label"
    if [[ $label == new ]]; then
        git diff --binary "$impl~3" "$impl" -- crates/yu-core/src |
            git -C "$d/new" apply --no-index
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
        bash "$here/check.sh" "$d" "$key" "$dest/release"
        bash "$here/link.sh" "$dest/release" "$d/run-$key"
    done
done
old="$d/build-base-plain/release"
new="$d/build-new-plain/release"
bash "$here/time.sh" "$d" "$cpu" words "$old" "$new"
bash "$here/time.sh" "$d" "$cpu" paired
v2=${V2:-$HOME/.cache/yuami-bench-2026-12-30/v2}
if [[ -d "$v2/ev" ]]; then
    python3 -B "$here/../2026-12-30-ssa/controls.py" "$d/control" inputs "$v2/ev"
    bash "$here/time.sh" "$d" "$cpu" daily
    taskset -c "$cpu" python3 -B "$here/paired.py" "$d" --focus >"$d/focus.csv"
    python3 -B "$here/paired.py" "$d/focus.csv" --focus >"$d/focus.txt"
else
    ln -s "$here/../2026-12-30-ssa-callbacks/daily" "$d/control"
fi
bash "$here/time.sh" "$d" "$cpu" everyday
if command -v valgrind >/dev/null && command -v callgrind_annotate >/dev/null; then
    taskset -c "$aux" bash "$here/instructions.sh" "$d" base="$old" plain="$new"
    taskset -c "$aux" bash "$here/distinct.sh" "$d" "$d/plain-count"
    if [[ -f "$d/control/bytes.yu" ]]; then
        taskset -c "$aux" bash "$here/inspect.sh" "$d"
    fi
fi
cargo rustc --manifest-path "$d/new/Cargo.toml" --release --locked --target-dir "$d/play" \
    -p yu-playground --target wasm32-unknown-unknown --lib -- -C link-arg=-z -C link-arg=stack-size=16777216
wasm-bindgen --target nodejs --out-dir "$d/wasm" "$d/play/wasm32-unknown-unknown/release/yu_playground.wasm"
node "$here/play.cjs" "$d" >"$d/play.log"

#!/usr/bin/env bash
# Run from the repository root on Linux with a fresh directory and a free CPU.
set -euo pipefail
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
here=$(realpath "$(dirname "$0")")
mkdir "${1:?new directory}"
d=$(realpath "$1")
cpu=${2:-6}
base=ac2ac5e54e
impl=7f972431a2
bash "$here/inputs.sh" "$d"
for label in base new; do
    mkdir "$d/$label"
    git archive "$base" | tar xf - -C "$d/$label"
    if [[ $label == new ]]; then
        git diff --binary "$impl^" "$impl" -- crates/yu-core/src | git -C "$d/new" apply --no-index
    fi
    for mode in plain jit; do
        features=syntax,pdf,ssa
        if [[ $mode == jit ]]; then features+=,jit; fi
        dest="$d/build-$label-$mode"
        cargo build --release --locked --target-dir "$dest" \
            --manifest-path "$d/$label/Cargo.toml" -p yu-core --features "$features" --lib --bin yuami
        bash "$here/verify.sh" "$d" "$label" "$mode" "$dest/release"
    done
    for name in stop reply product; do
        taskset -c "$cpu" "$d/bench-$label-plain" "$d/compare/$name.yu" 2 >"$d/pilot-$label-$name.tsv"
    done
done
taskset -c "$cpu" python3 -B "$here/compare.py" "$d" >"$d/paired.csv"
python3 -B "$here/compare.py" "$d/paired.csv" >"$d/paired.txt"
bash "$here/../2026-12-29-word-counts/link.sh" "$here/probe.rs" "$d/build-new-jit/release" "$d/probe"
taskset -c "$cpu" python3 -B "$here/probe.py" "$d" >"$d/probe.tsv"
python3 -B "$here/probe.py" "$d/probe.tsv" >"$d/probe.txt"

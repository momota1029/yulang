#!/usr/bin/env bash
# Invoke from the repository root on Linux with a fresh directory and a free CPU.
set -euo pipefail
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
here=$(realpath "$(dirname "$0")")
mkdir "${1:?new directory}"
d=$(realpath "$1")
cpu=${2:-6}
base=35039d73d8
impl=2084b42f7e
bash "$here/inputs.sh" "$d"
for label in base new; do
    mkdir "$d/$label"
    git archive "$base" | tar xf - -C "$d/$label"
    if [[ $label == new ]]; then
        git diff --binary "$impl^" "$impl" -- crates/yu-core/src | git -C "$d/new" apply --no-index
    fi
    cargo build --release --locked --target-dir "$d/build-$label" \
        --manifest-path "$d/$label/Cargo.toml" -p yu-core --features syntax,pdf,ssa,jit --lib --bin yuami
    bin="$d/build-$label/release"
    bash "$here/verify.sh" "$d" "$label" "$bin"
    taskset -c "$cpu" "$d/bench-$label" "$d/compare/batch_65536.yu" 1 >"$d/pilot-$label.tsv"
done
bash "$here/../2026-12-29-word-counts/link.sh" "$here/residency.rs" "$bin" "$d/residency"
taskset -c "$cpu" "$d/residency" "$d/timed/first_65536_32768_0.yu" >"$d/pages.tsv"
taskset -c "$cpu" python3 -B "$here/compare.py" "$d" >"$d/paired.csv"
python3 -B "$here/compare.py" "$d/paired.csv" >"$d/paired.txt"

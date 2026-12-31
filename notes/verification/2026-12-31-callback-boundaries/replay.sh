#!/usr/bin/env bash
# From the repository root, with a new output directory and one Linux CPU.
set -euo pipefail
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
here=$(realpath "$(dirname "$0")")
prev=$here/../2026-12-30-map-and-text
cpu=${2:-6}
base=0015257fac
impl=ae2a131264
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

python3 -B "$here/cases.py" "$d"
link=notes/verification/2026-12-29-word-counts/link.sh
export CARGO_TARGET_DIR="$d/target"
bin=$CARGO_TARGET_DIR/release
for mode in base jit; do
    src=$d/src-$mode
    mkdir "$src"
    git archive "$base" | tar xf - -C "$src"
    if [[ $mode == jit ]]; then
        git diff --binary "$impl^" "$impl" -- crates/yu-core/src |
            git -C "$src" apply --no-index
        cargo clean --release --locked -p yu-core --manifest-path "$src/Cargo.toml"
    fi
    cargo build --release --locked -j3 --manifest-path "$src/Cargo.toml" \
        -p yu-core --features syntax,pdf,jit --lib >"$out/build-$mode.log" 2>&1
    bash "$prev/link.sh" "$bin" "$d/run-$mode"
    bash "$link" notes/verification/2026-12-30-indexed-sums/check.rs "$bin" "$d/check-$mode"
    bash "$link" notes/verification/2026-12-30-everyday-integration/depth.rs "$bin" "$d/depth-$mode"
    "$d/check-$mode" "$d"/cases/*.yu >"$out/check-$mode.tsv"
    "$d/depth-$mode" "$d"/cases/*.yu >"$out/depth-$mode.tsv"
done
cmp "$out"/depth-{base,jit}.tsv
cmp <(cut -f1,7 "$out/check-base.tsv") <(cut -f1,7 "$out/check-jit.tsv")
cut -f1,7 "$out/check-jit.tsv" >"$out/outputs.tsv"
bash "$link" "$here/../2026-12-31-checked-floats/probe.rs" "$bin" "$d/probe"
taskset -c "$cpu" "$d/probe" "$d"/cases/*.yu >"$out/probe.tsv"
taskset -c "$cpu" python3 -B "$here/measure.py" "$d" >"$out/pairs.csv"
python3 -B "$here/measure.py" "$out/pairs.csv" >"$out/pairs.txt"
v2=${V2:-$HOME/.cache/yuami-bench-2026-12-30/v2}
if [[ -d "$v2/ev" ]]; then
    python3 -B "$here/../2026-12-30-ssa/controls.py" "$d/control" inputs "$v2/ev"
    daily=$here/../2026-12-31-recursive-code/measure.py
    taskset -c "$cpu" python3 -B "$daily" "$d" daily >"$out/daily.csv"
    python3 -B "$daily" "$out/daily.csv" >"$out/daily.txt"
    taskset -c "$cpu" python3 -B "$here/measure.py" "$d" control >"$out/control.csv"
    python3 -B "$here/measure.py" "$out/control.csv" >"$out/control.txt"
fi

#!/usr/bin/env bash
# From the repository root, with a new output directory and one Linux CPU.
set -euo pipefail
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
here=$(realpath "$(dirname "$0")")
prev=$here/../2026-12-30-map-and-text
cpu=${2:-6}
base=4db43df15c
impl=ad049b3164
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
        git diff --binary "$impl~3" "$impl" -- crates/yu-core/src |
            git -C "$src" apply --no-index
        cargo clean --release --locked -p yu-core --manifest-path "$src/Cargo.toml"
    fi
    cargo build --release --locked -j4 --manifest-path "$src/Cargo.toml" \
        -p yu-core --features syntax,pdf,jit --lib >"$out/build-$mode.log" 2>&1
    bash "$prev/link.sh" "$bin" "$d/run-$mode"
    bash "$link" notes/verification/2026-12-30-indexed-sums/check.rs "$bin" "$d/check-$mode"
    bash "$link" notes/verification/2026-12-30-everyday-integration/depth.rs "$bin" "$d/depth-$mode"
    bash "$link" "$here/probe.rs" "$bin" "$d/probe-$mode"
    "$d/probe-$mode" "$d"/cases/*.yu >"$out/probe-$mode.tsv"
    "$d/check-$mode" "$d"/cases/*.yu >"$out/check-$mode.tsv"
    "$d/depth-$mode" "$d"/cases/*.yu >"$out/depth-$mode.tsv"
done
cmp "$out"/depth-{base,jit}.tsv
cmp <(cut -f1,7 "$out/check-base.tsv") <(cut -f1,7 "$out/check-jit.tsv")
cut -f1,7 "$out/check-jit.tsv" >"$out/outputs.tsv"
cmp <(cut -f1,9 "$out/probe-base.tsv") "$out/outputs.tsv"
cmp <(cut -f1,9 "$out/probe-jit.tsv") "$out/outputs.tsv"
pairs=$here/../2026-12-31-callback-boundaries/measure.py
taskset -c "$cpu" python3 -B "$pairs" "$d" >"$out/pairs.csv"
python3 -B "$pairs" "$out/pairs.csv" >"$out/pairs.txt"
mkdir "$d/control"
cp "$here"/daily/*.yu "$here"/../2026-12-30-ssa-callbacks/daily/{bank,log,wordcount}.yu "$d/control/"
daily=$here/../2026-12-31-recursive-code/measure.py
taskset -c "$cpu" python3 -B "$daily" "$d" daily >"$out/daily.csv"
python3 -B "$daily" "$out/daily.csv" >"$out/daily.txt"
taskset -c "$cpu" python3 -B "$here/alternate.py" "$d" >"$out/alternate.csv"
python3 -B "$here/alternate.py" "$out/alternate.csv" >"$out/alternate.txt"
echo 'engine,case,session,round,ns' > "$out/peers.csv"
for s in 0 1 2; do
    taskset -c "$cpu" python3 -B "$here/peers.py" "$s" >> "$out/peers.csv"
    taskset -c "$cpu" node "$here/peers.cjs" "$s" >> "$out/peers.csv"
done
python3 -B "$here/peers.py" "$out/peers.csv" > "$out/peers.txt"

#!/usr/bin/env bash
# Pass a new output directory and one Linux CPU from the repository root.
set -euo pipefail
ulimit -s 65536
ulimit -c 0
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
here=$(realpath "$(dirname "$0")")
notes=$here/..
cpu=${2:-6}
base=20fd16827a
impl=47033cfa3b
if [[ ${FIRST:-0} == 1 ]]; then impl=5b4d49d62e; fi
mkdir "${1:?new directory}"
out=$(realpath "$1")
df -h "$out"
d=$(mktemp -d "$out/work.XXXXXXXX")
cleanup() {
    if [[ $d == "$out"/work.* && ! -L $d ]]; then rm -r -- "$d"; fi
    df -h "$out"
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM
export CARGO_TARGET_DIR=$d/target
bin=$CARGO_TARGET_DIR/release
link=$notes/2026-12-29-word-counts/link.sh
mkdir "$d"/{control,paths,cases}
cp "$notes/2026-12-31-call-windows"/daily/*.yu "$notes/2026-12-30-ssa-callbacks"/daily/{bank,log,wordcount}.yu "$d/control/"
cp "$d/control/"{gcd,bytes}.yu "$here/cases/"*.yu "$d/cases/"
for f in "$d/control/"{gcd,bytes,life,knapsack}.yu; do
    sed '1{/^use std::time::\*$/d;}' "$f" >"$d/paths/${f##*/}"
done
python3 -B "$here/variants.py" "$d/variants"

for mode in base jit; do
    src=$d/$mode
    mkdir "$src"
    git archive "$base" | tar xf - -C "$src"
    if [[ $mode == jit ]]; then
        git diff --binary "7d47af51ba" "$impl" -- crates/yu-core/src | git -C "$src" apply --no-index
    fi
    cargo build --locked --release -j4 -p yu-core --features syntax,pdf,jit --lib \
        --manifest-path "$src/Cargo.toml" >"$out/build-$mode.log" 2>&1
    bash "$notes/2026-12-30-map-and-text/link.sh" "$bin" "$d/run-$mode"
    bash "$link" "$here/path.rs" "$bin" "$d/path-$mode"
    bash "$link" "$notes/2026-12-30-indexed-sums/check.rs" "$bin" "$d/check-$mode"
    "$d/path-$mode" "$d/paths/"*.yu "$here/cases/"*.yu >"$out/path-$mode.tsv"
    "$d/check-$mode" "$d/paths/"*.yu "$here/cases/"*.yu "$d/variants/"*.yu >"$out/check-$mode.tsv"
    if [[ $mode == jit && ${FIRST:-0} != 1 ]]; then
        bash "$notes/2026-12-31-jit-creation/release.sh" "$bin" "$d/tests" >"$out/release.log"
    fi
    cargo clean -p yu-core --release --locked --manifest-path "$src/Cargo.toml"
done
cut -f1,7 "$out/check-base.tsv" >"$out/check.tsv"
cut -f1,7 "$out/check-jit.tsv" | cmp - "$out/check.tsv"
cut -f1,2,10 "$out/path-base.tsv" >"$out/expected.tsv"
cut -f1,2,10 "$out/path-jit.tsv" | cmp - "$out/expected.tsv"

measure() {
    local name=$1 script=$2
    /usr/bin/time -o "$out/meter.tsv" -a -f "$name\t%e\t%x" timeout 180 taskset -c "$cpu" \
        python3 -B "$script" "$d" "$name" >"$out/$name.csv"
    python3 -B "$script" "$out/$name.csv" >"$out/$name.txt"
}
measure bench "$here/bench.py"
measure daily "$notes/2026-12-31-recursive-code/measure.py"

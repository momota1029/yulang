#!/usr/bin/env bash
# Use an unused output directory and a Linux logical CPU.
set -euo pipefail
ulimit -c 0
ulimit -s 65536
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
here=$(realpath "$(dirname "$0")")
notes=$here/..
cpu=${2:-6}
mkdir "${1:?new output directory}"
out=$(realpath "$1")
d=$(mktemp -d "$out/work.XXXXXXXX")
cleanup() {
    if [[ $d == "$out"/work.* && ! -L $d ]]; then rm -r -- "$d"; fi
    df -h "$out"
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM
df -h "$out"
export CARGO_TARGET_DIR=$d/target
bin=$CARGO_TARGET_DIR/release
base=a208d80d17
impl=8e36de9097
mkdir "$d/control"
cp "$notes/2026-12-31-call-windows"/daily/*.yu "$notes/2026-12-30-ssa-callbacks"/daily/{bank,log,wordcount}.yu "$d/control/"
python3 -B "$here/prepare.py" "$d"
python3 -B "$here/variants.py" "$d/variants"
for version in prior base jit; do
    src=$d/$version
    mkdir "$src"
    rev=$base
    if [[ $version == prior ]]; then rev=20fd16827a; fi
    git archive "$rev" | tar xf - -C "$src"
    if [[ $version == jit ]]; then
        git diff --binary "$impl~4" "$impl" -- crates/yu-core/src | git -C "$src" apply --no-index
    fi
    cargo build --release --locked -p yu-core -j4 --features syntax,pdf,jit --lib \
        --manifest-path "$src/Cargo.toml" >"$out/build-$version.log" 2>&1
    bash "$notes/2026-12-30-map-and-text/link.sh" "$bin" "$d/run-$version"
    if [[ $version != prior ]]; then
        bash "$notes/2026-12-29-word-counts/link.sh" "$notes/2026-12-30-indexed-sums/check.rs" "$bin" "$d/check-$version"
        "$d/check-$version" "$d/cases/"*.yu "$d/maps/compare/"*.yu >"$d/check-$version.tsv"
        "$d/check-$version" "$d/variants/"*.yu >"$d/diff-$version.tsv"
        awk 'FNR != 1 || NR == 1' "$d/check-$version.tsv" "$d/diff-$version.tsv" | cut -f1,7 >"$out/answers-$version.tsv"
    fi
    if [[ $version == jit ]]; then
        bash "$notes/2026-12-29-word-counts/link.sh" "$notes/2026-12-30-everyday-integration/depth.rs" "$bin" "$d/depth"
        "$d/depth" "$d/variants/"*.yu "$d/maps/compare/"{pairs,captured-int}.yu >"$d/depth.tsv"
        cut -f1-3 "$d/depth.tsv" >"$out/depth.tsv"
        cmp "$here/depth.tsv" "$out/depth.tsv"
        bash "$notes/2026-12-31-jit-creation/release.sh" "$bin" "$d/tests" >"$out/release.log"
    fi
    cargo clean --release -p yu-core --locked --manifest-path "$src/Cargo.toml"
done
cmp "$out/answers-base.tsv" "$out/answers-jit.tsv"
cmp "$here/answers.tsv" "$out/answers-jit.tsv"
bash "$here/count.sh" "$d" "$out" prior base jit
python3 -B "$here/instructions.py" "$d" prior base jit >"$out/instructions.tsv"
bash "$here/measure.sh" "$d" "$out" "$cpu" previous trees daily peers
bash "$here/ordered.sh" "$d" "$out" "$cpu"
/usr/bin/time -a -o "$out/meter.tsv" -f 'recheck\t%e\t%x' timeout 40 taskset -c "$cpu" \
    python3 -B "$here/recheck.py" "$d" >"$out/recheck.csv"
python3 -B "$here/recheck.py" "$out/recheck.csv" >"$out/recheck.txt"
for version in base jit; do ln -s "$d/run-$version" "$d/checks/run-$version"; done
bash "$here/count.sh" "$d/checks" "$out" base jit
python3 -B "$here/instructions.py" "$d/checks" base jit >"$out/offpath.tsv"

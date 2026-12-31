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
base=d1943a8d43
impl=17700d1260
case ${YUAMI_STAGE:-final} in
    initial) impl=$impl~5 ;;
    intermediate) impl=$impl~3 ;;
    split) impl=$impl~1 ;;
    final) ;;
    *) exit 2 ;;
esac
prior=$notes/2026-12-31-tree-updates
link=$notes/2026-12-29-word-counts/link.sh
mkdir "$d/control"
cp "$notes/2026-12-31-call-windows"/daily/*.yu "$notes/2026-12-30-ssa-callbacks"/daily/{bank,log,wordcount}.yu "$d/control/"
python3 -B "$prior/prepare.py" "$d"
python3 -B "$prior/variants.py" "$d/variants"
python3 -B "$notes/2026-12-31-tree-folds/trees.py" "$d"
cp "$d/trees/"* "$d/cases/"
for version in base jit; do
    src=$d/$version
    mkdir "$src"
    git archive "$base" | tar xf - -C "$src"
    if [[ $version == jit ]]; then
        git diff --binary aa535110f4 "$impl" -- crates/yu-core/src | git -C "$src" apply --no-index
    fi
    cargo build --release --locked -p yu-core -j4 --features syntax,pdf,jit --lib \
        --manifest-path "$src/Cargo.toml" >"$out/build-$version.log" 2>&1
    bash "$notes/2026-12-30-map-and-text/link.sh" "$bin" "$d/run-$version"
    bash "$link" "$notes/2026-12-30-indexed-sums/check.rs" "$bin" "$d/check-$version"
    bash "$link" "$here/alloc.rs" "$bin" "$d/alloc-$version"
    for group in cases extra; do
        files=("$d/cases/"*.yu)
        if [[ $group == extra ]]; then files=("$here/extra/"*.yu); fi
        /usr/bin/time -a -o "$out/meter.tsv" -f "$group-$version\t%e\t%x" \
            timeout 100 taskset -c "$cpu" "$d/alloc-$version" "${files[@]}" >"$d/$group-$version.tsv"
    done
    awk 'FNR != 1 || NR == 1' "$d/cases-$version.tsv" "$d/extra-$version.tsv" >"$out/storage-$version.tsv"
    "$d/check-$version" "$d/cases/"*.yu "$d/small/"*.yu "$d/variants/"*.yu "$d/maps/compare/"*.yu "$here/extra/"*.yu \
        | cut -f1,7 >"$out/answers-$version.tsv"
    if [[ $version == jit ]]; then
        bash "$link" "$notes/2026-12-30-everyday-integration/depth.rs" "$bin" "$d/depth"
        "$d/depth" "$d/variants/"*.yu "$d/maps/compare/"{pairs,captured-int}.yu | cut -f1-3 >"$out/depth.tsv"
        cmp "$here/depth.tsv" "$out/depth.tsv"
        bash "$notes/2026-12-31-jit-creation/release.sh" "$bin" "$d/tests" >"$out/release.log"
    fi
    cargo clean --release -p yu-core --locked --manifest-path "$src/Cargo.toml"
done
cmp "$out/answers-base.tsv" "$out/answers-jit.tsv"
cmp "$here/answers.tsv" "$out/answers-jit.tsv"
cmp <(cut -f1,8 "$out/storage-base.tsv") <(cut -f1,8 "$out/storage-jit.tsv")
cp "$here/extra/"* "$d/cases/"
bash "$prior/measure.sh" "$d" "$out" "$cpu" peers
bash "$prior/ordered.sh" "$d" "$out" "$cpu"
/usr/bin/time -a -o "$out/meter.tsv" -f 'trees\t%e\t%x' timeout 180 taskset -c "$cpu" \
    python3 -B "$here/trees.py" "$d" >"$out/trees.csv"
python3 -B "$here/trees.py" "$out/trees.csv" >"$out/trees.txt"
bash "$prior/measure.sh" "$d" "$out" "$cpu" daily
bash "$prior/count.sh" "$d" "$out" base jit
python3 -B "$prior/instructions.py" "$d" base jit >"$out/instructions.tsv"
/usr/bin/time -a -o "$out/meter.tsv" -f 'recheck\t%e\t%x' timeout 40 taskset -c "$cpu" \
    python3 -B "$prior/recheck.py" "$d" >"$out/recheck.csv"
python3 -B "$prior/recheck.py" "$out/recheck.csv" >"$out/recheck.txt"
for version in base jit; do ln -s "$d/run-$version" "$d/checks/run-$version"; done
bash "$prior/count.sh" "$d/checks" "$out" base jit
python3 -B "$prior/instructions.py" "$d/checks" base jit >"$out/offpath.tsv"

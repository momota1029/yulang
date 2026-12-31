#!/usr/bin/env bash
# Use a fresh output directory and an idle Linux logical CPU.
set -euo pipefail
ulimit -c 0
ulimit -s 65536
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
here=$(realpath "$(dirname "$0")")
notes=$here/..
cpu=${2:-6}
YUAMI_STAGE=${YUAMI_STAGE:-final}
[[ $YUAMI_STAGE == final || $YUAMI_STAGE == consumers ]]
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
prior=$notes/2026-12-31-tree-updates
link=$notes/2026-12-29-word-counts/link.sh
mkdir "$d/control"
cp "$notes/2026-12-31-call-windows"/daily/*.yu "$notes/2026-12-30-ssa-callbacks"/daily/{bank,log,wordcount}.yu "$d/control/"
python3 -B "$here/prepare.py" "$d"
dict=$notes/2026-12-31-map-construction
python3 -B "$dict/prepare.py" "$d/dict"
cp "$here/peer.ml" "$d/"
(cd "$d" && ocamlopt -I +unix unix.cmxa peer.ml -o run-ocaml)
base=a98416342658e1623b3822915c77caa8e26ca7e3
cps=crates/yu-core/src/effect/nominal/syntax/script/cps
impl=6a37748f750123a21b99af42e802721d16d8a244
if [[ $YUAMI_STAGE == consumers ]]; then impl=d203dc4d7fbd7ae8e4ac178ecc1b96a14af7883e; fi
for version in base jit; do
    src=$d/$version
    mkdir "$src"
    git archive "$base" | tar xf - -C "$src"
    if [[ $version == jit ]]; then git archive "$impl" | tar xf - -C "$src/$cps"; fi
    cargo build --release --locked -p yu-core -j4 --features syntax,pdf,jit --lib \
        --manifest-path "$src/Cargo.toml" >"$out/build-$version.log" 2>&1
    bash "$notes/2026-12-30-map-and-text/link.sh" "$bin" "$d/run-$version"
    bash "$link" "$notes/2026-12-30-indexed-sums/check.rs" "$bin" "$d/check-$version"
    bash "$link" "$notes/2026-12-31-node-storage/alloc.rs" "$bin" "$d/alloc-$version"
    "$d/check-$version" "$d/cases/"*.yu "$d/small/"*.yu | cut -f1,7 >"$out/answers-$version.tsv"
    cmp "$here/answers.tsv" "$out/answers-$version.tsv"
    /usr/bin/time -a -o "$out/meter.tsv" -f "alloc-$version\t%e\t%x" \
        timeout 100 taskset -c "$cpu" "$d/alloc-$version" "$d/cases/"*.yu >"$out/storage-$version.tsv"
    if [[ $version == jit && $YUAMI_STAGE == final ]]; then
        bash "$link" "$notes/2026-12-30-everyday-integration/depth.rs" "$bin" "$d/depth"
        "$d/depth" "$d/cases/"*.yu "$d/small/"*.yu |cut -f1-3 >"$out/depth.tsv"
        cmp "$here/depth.tsv" "$out/depth.tsv"
        bash "$notes/2026-12-31-jit-creation/release.sh" "$bin" "$d/tests" >"$out/release.log"
    fi
    if [[ $version == base ]]; then
        cargo clean --release -p yu-core --locked --manifest-path "$src/Cargo.toml"
    fi
done
cmp <(cut -f1,8 "$out/storage-base.tsv") <(cut -f1,8 "$out/storage-jit.tsv")
/usr/bin/time -a -o "$out/meter.tsv" -f 'compare\t%e\t%x' timeout 150 taskset -c "$cpu" \
    python3 -B "$here/compare.py" "$d" >"$out/compare.csv"
python3 -B "$here/compare.py" "$out/compare.csv" >"$out/compare.txt"
ln -s "$d/run-base" "$d/run-jit" "$d/dict/"
/usr/bin/time -a -o "$out/meter.tsv" -f 'dict\t%e\t%x' timeout 110 taskset -c "$cpu" \
    python3 -B "$dict/compare.py" "$d/dict" >"$out/dict.csv"
python3 -B "$dict/compare.py" "$out/dict.csv" >"$out/dict.txt"
bash "$prior/measure.sh" "$d" "$out" "$cpu" daily
if [[ $YUAMI_STAGE == final ]]; then
    python3 -B "$here/paths.py" "$d/extra" --prepare
    bash "$link" "$here/steps.rs" "$bin" "$d/steps"
    "$d/steps" "$d/cases/"*.yu "$d/extra/cases/"*.yu >"$out/steps.tsv"
    ln -s "$d/run-base" "$d/run-jit" "$d/extra/"
    for version in base jit; do
        "$d/check-$version" "$d/extra/cases/"*.yu |cut -f1,7 |cmp - "$here/extra.tsv"
    done
    /usr/bin/time -a -o "$out/meter.tsv" -f 'paths\t%e\t%x' timeout 125 taskset -c "$cpu" \
        python3 -B "$here/paths.py" "$d/extra" >"$out/paths.csv"
    python3 -B "$here/paths.py" "$out/paths.csv" >"$out/paths.txt"
    bash "$here/controls.sh" "$d" "$out" "$cpu"
fi

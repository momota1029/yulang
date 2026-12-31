#!/usr/bin/env bash
# Use a fresh output directory and an idle Linux logical CPU.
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
link=$notes/2026-12-29-word-counts/link.sh
mkdir "$d/control"
cp "$notes/2026-12-31-call-windows"/daily/*.yu "$notes/2026-12-30-ssa-callbacks"/daily/{bank,log,wordcount}.yu "$d/control/"
prior=$notes/2026-12-31-pair-traversals
python3 -B "$prior/prepare.py" "$d"
python3 -B "$prior/paths.py" "$d/extra" --prepare
python3 -B "$here/rows.py" "$d/rows" --prepare
cp "$prior/peer.ml" "$d/"
(cd "$d" && ocamlopt -I +unix unix.cmxa peer.ml -o run-ocaml)
base=a71e2b8503c8a7320cccbbaa625460566eafd02c
cps=crates/yu-core/src/effect/nominal/syntax/script/cps
impl=31511aacc7cefe10aed0e599d06a4bce721b4ad5
for version in base jit; do
    src=$d/$version
    mkdir "$src"
    git archive "$base" | tar xf - -C "$src"
    if [[ $version == jit ]]; then git archive "$impl" | tar xf - -C "$src/$cps"; fi
    cargo build --release --locked -p yu-core -j4 --features syntax,pdf,jit --lib \
        --manifest-path "$src/Cargo.toml" >"$out/build-$version.log" 2>&1
    bash "$notes/2026-12-30-map-and-text/link.sh" "$bin" "$d/run-$version"
    bash "$here/cold-link.sh" "$bin" "$d/run-cold-$version"
    bash "$link" "$notes/2026-12-30-indexed-sums/check.rs" "$bin" "$d/check-$version"
    bash "$link" "$notes/2026-12-31-node-storage/alloc.rs" "$bin" "$d/alloc-$version"
    bash "$link" "$prior/steps.rs" "$bin" "$d/steps-$version"
    "$d/check-$version" "$d/cases/"*.yu "$d/small/"*.yu |cut -f1,7 |cmp - "$prior/answers.tsv"
    "$d/check-$version" "$d/extra/cases/"*.yu |cut -f1,7 |cmp - "$prior/extra.tsv"
    "$d/check-$version" "$d/rows/cases/"*.yu |cut -f1,7 |cmp - "$here/answers.tsv"
    "$d/steps-$version" "$d/rows/cases/"*.yu >"$out/steps-$version.tsv"
    /usr/bin/time -a -o "$out/meter.tsv" -f "alloc-$version\t%e\t%x" \
        timeout 150 taskset -c "$cpu" "$d/alloc-$version" "$d/rows/cases/"*.yu >"$out/storage-$version.tsv"
    if [[ $version == base ]]; then
        cargo clean --release -p yu-core --locked --manifest-path "$src/Cargo.toml"
    else
        bash "$link" "$notes/2026-12-30-everyday-integration/depth.rs" "$bin" "$d/depth"
        "$d/depth" "$d/rows/cases/"*.yu "$d/cases/"*.yu |cut -f1-3 >"$out/depth.tsv"
        cmp "$here/depth.tsv" "$out/depth.tsv"
        bash "$notes/2026-12-31-jit-creation/release.sh" "$bin" "$d/tests" >"$out/release.log"
    fi
done
cmp <(cut -f1,8 "$out/storage-base.tsv") <(cut -f1,8 "$out/storage-jit.tsv")
for group in extra rows; do ln -s "$d/run-base" "$d/run-jit" "$d/$group/"; done
bash "$here/measure.sh" "$d" "$out" "$cpu"
mkdir "$out/recheck"
bash "$here/measure.sh" "$d" "$out/recheck" "$cpu"

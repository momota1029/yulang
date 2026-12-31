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
prior=$notes/2026-12-31-tree-updates
link=$notes/2026-12-29-word-counts/link.sh
mkdir "$d/control"
cp "$notes/2026-12-31-call-windows"/daily/*.yu "$notes/2026-12-30-ssa-callbacks"/daily/{bank,log,wordcount}.yu "$d/control/"
python3 -B "$here/prepare.py" "$d"
base=399d9c2ca5
case ${YUAMI_STAGE:-final} in
    direct) impl=8d1c2dd5af ;;
    final) impl=8884289c23 ;;
    ab) base=8d1c2dd5af; impl=8884289c23 ;;
    *) exit 2 ;;
esac
for version in base jit; do
    ref=$base
    if [[ $version == jit ]]; then ref=$impl; fi
    src=$d/$version
    mkdir "$src"
    git archive "$ref" | tar xf - -C "$src"
    cargo build --release --locked -p yu-core -j4 --features syntax,pdf,jit --lib \
        --manifest-path "$src/Cargo.toml" >"$out/build-$version.log" 2>&1
    bash "$notes/2026-12-30-map-and-text/link.sh" "$bin" "$d/run-$version"
    bash "$link" "$notes/2026-12-30-indexed-sums/check.rs" "$bin" "$d/check-$version"
    bash "$link" "$notes/2026-12-31-node-storage/alloc.rs" "$bin" "$d/alloc-$version"
    /usr/bin/time -a -o "$out/meter.tsv" -f "alloc-$version\t%e\t%x" \
        timeout 100 taskset -c "$cpu" "$d/alloc-$version" "$d/cases/"*.yu >"$out/storage-$version.tsv"
    "$d/check-$version" "$d/cases/"*.yu "$d/small/"*.yu |cut -f1,7 >"$out/answers-$version.tsv"
    "$d/check-$version" "$here/guard/"*.yu |cut -f1,7 |cmp - "$here/guard.tsv"
    if [[ $version == jit ]]; then
        bash "$link" "$notes/2026-12-30-everyday-integration/depth.rs" "$bin" "$d/depth"
        "$d/depth" "$d/small/"*.yu |cut -f1-3 >"$out/depth.tsv"
        cmp "$here/depth.tsv" "$out/depth.tsv"
        bash "$notes/2026-12-31-jit-creation/release.sh" "$bin" "$d/tests" >"$out/release.log"
    fi
    cargo clean --release -p yu-core --locked --manifest-path "$src/Cargo.toml"
done
cmp "$out/answers-base.tsv" "$out/answers-jit.tsv"
cmp "$here/answers.tsv" "$out/answers-jit.tsv"
cmp <(cut -f1,8 "$out/storage-base.tsv") <(cut -f1,8 "$out/storage-jit.tsv")
bash "$here/peer.sh" "$d" "$out" "$cpu"
bash "$here/count.sh" "$d" "$out" base jit
python3 -B "$here/instructions.py" "$d" base jit >"$out/instructions.tsv"
/usr/bin/time -a -o "$out/meter.tsv" -f 'lookups\t%e\t%x' timeout 180 taskset -c "$cpu" \
    python3 -B "$here/lookups.py" "$d" >"$out/lookups.csv"
python3 -B "$here/lookups.py" "$out/lookups.csv" >"$out/lookups.txt"
bash "$prior/measure.sh" "$d" "$out" "$cpu" daily
sed '/^let () =/,$d' "$here/peer.ml" > "$d/cross.ml"
cat "$here/serve.ml" >> "$d/cross.ml"
(cd "$d" && ocamlopt -I +unix unix.cmxa cross.ml -o run-ocaml)
/usr/bin/time -a -o "$out/meter.tsv" -f 'cross\t%e\t%x' timeout 60 taskset -c "$cpu" \
    python3 -B "$here/cross.py" "$d" >"$out/cross.csv"
python3 -B "$here/cross.py" "$out/cross.csv" >"$out/cross.txt"

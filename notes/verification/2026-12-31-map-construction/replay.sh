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
peer=$notes/2026-12-31-map-lookups
base=4662165dba0664932f74957d710a2962d3c5522e
# Pin just the CPS subtrees, isolating the runtime changes from parallel work on main.
cps=crates/yu-core/src/effect/nominal/syntax/script/cps
pairs=c8cdfd893919fa58d71224b0df3178b16722118d
compact=3e49272c5e2990094a51a93dd9e73876b05a684a
indexed=a40a42528ec33d28e9644ec72267c5f75cd769f3
old=$(git rev-parse "$base:$cps")
stage=${YUAMI_STAGE:-final}
versions=(base jit)
case $stage in
    pairs) impl=$pairs ;;
    compact) impl=$compact ;;
    final) impl=$indexed ;;
    recheck) versions=(base compact jit); impl=$indexed ;;
    ab) old=$pairs; impl=$compact ;;
    *) exit 2 ;;
esac
for version in "${versions[@]}"; do
    tree=$old
    if [[ $version == compact ]]; then tree=$compact; fi
    if [[ $version == jit ]]; then tree=$impl; fi
    src=$d/$version
    mkdir "$src"
    git archive "$base" | tar xf - -C "$src"
    git archive "$tree" | tar xf - -C "$src/$cps"
    cargo build --release --locked -p yu-core -j4 --features syntax,pdf,jit --lib \
        --manifest-path "$src/Cargo.toml" >"$out/build-$version.log" 2>&1
    bash "$notes/2026-12-30-map-and-text/link.sh" "$bin" "$d/run-$version"
    if [[ $stage == recheck ]]; then
        cargo clean --release -p yu-core --locked --manifest-path "$src/Cargo.toml"
        continue
    fi
    bash "$link" "$notes/2026-12-30-indexed-sums/check.rs" "$bin" "$d/check-$version"
    bash "$link" "$notes/2026-12-31-node-storage/alloc.rs" "$bin" "$d/alloc-$version"
    /usr/bin/time -a -o "$out/meter.tsv" -f "alloc-$version\t%e\t%x" \
        timeout 100 taskset -c "$cpu" "$d/alloc-$version" "$d/cases/"*.yu >"$out/storage-$version.tsv"
    "$d/check-$version" "$d/cases/"*.yu "$d/small/"*.yu |cut -f1,7 >"$out/answers-$version.tsv"
    "$d/check-$version" "$here/guard/"*.yu |cut -f1,7 |cmp - "$here/guard.tsv"
    if [[ $stage == compact || $stage == final ]]; then
        "$d/check-$version" "$here/read/"*.yu |cut -f1,7 |cmp - "$here/read.tsv"
        /usr/bin/time -a -o "$out/meter.tsv" -f "read-$version\t%e\t%x" \
            timeout 100 taskset -c "$cpu" "$d/alloc-$version" "$here/read/"*.yu >"$out/read-$version.tsv"
        cut -f1,8 "$out/read-$version.tsv" |cmp - "$here/read.tsv"
    fi
    if [[ $version == jit ]]; then
        bash "$link" "$notes/2026-12-30-everyday-integration/depth.rs" "$bin" "$d/depth"
        "$d/depth" "$d/small/"*.yu |cut -f1-3 >"$out/depth.tsv"
        cmp "$here/depth.tsv" "$out/depth.tsv"
        bash "$notes/2026-12-31-jit-creation/release.sh" "$bin" "$d/tests" >"$out/release.log"
    fi
    cargo clean --release -p yu-core --locked --manifest-path "$src/Cargo.toml"
done
if [[ $stage == recheck ]]; then
    mkdir -p "$d/noise/cases"
    for version in "${versions[@]}"; do ln -s "$d/run-$version" "$d/noise/"; done
    cp "$d/control/log.yu" "$d/cases/literal."{yu,out} "$here/read/indexed.yu" "$d/noise/cases/"
    printf '52795\n' >"$d/noise/cases/log.out"
    printf '16725243\n' >"$d/noise/cases/indexed.out"
    /usr/bin/time -a -o "$out/meter.tsv" -f 'recheck\t%e\t%x' timeout 90 taskset -c "$cpu" \
        python3 -B "$here/recheck.py" "$d/noise" >"$out/recheck.csv"
    python3 -B "$here/recheck.py" "$out/recheck.csv" >"$out/recheck.txt"
    exit 0
fi
cmp "$out/answers-base.tsv" "$out/answers-jit.tsv"
cmp "$here/answers.tsv" "$out/answers-jit.tsv"
cmp <(cut -f1,8 "$out/storage-base.tsv") <(cut -f1,8 "$out/storage-jit.tsv")
if [[ $stage == pairs || $stage == compact ]]; then
    bash "$here/count.sh" "$d" "$out" base jit
    python3 -B "$here/instructions.py" "$d" base jit >"$out/instructions.tsv"
fi
/usr/bin/time -a -o "$out/meter.tsv" -f 'construct\t%e\t%x' timeout 110 taskset -c "$cpu" \
    python3 -B "$here/compare.py" "$d" >"$out/construct.csv"
python3 -B "$here/compare.py" "$out/construct.csv" >"$out/construct.txt"
if [[ $stage == ab ]]; then
    mv "$out/construct.csv" "$out/ab.csv"
    mv "$out/construct.txt" "$out/ab.txt"
    exit 0
fi
sed '/^let () =/,$d' "$peer/peer.ml" > "$d/cross.ml"
cat "$peer/serve.ml" >> "$d/cross.ml"
(cd "$d" && ocamlopt -I +unix unix.cmxa cross.ml -o run-ocaml)
/usr/bin/time -a -o "$out/meter.tsv" -f 'cross\t%e\t%x' timeout 60 taskset -c "$cpu" \
    python3 -B "$peer/cross.py" "$d" >"$out/cross.csv"
python3 -B "$peer/cross.py" "$out/cross.csv" >"$out/cross.txt"
if [[ $stage == compact || $stage == final ]]; then
    if [[ $stage == final ]]; then
        mkdir -p "$d/reads/cases"
        for version in base jit; do ln -s "$d/run-$version" "$d/reads/"; done
        cp "$here/read/"*.yu "$d/reads/cases/"
        printf '16725243\n' >"$d/reads/cases/indexed.out"
        printf '1042441\n' >"$d/reads/cases/scan.out"
        /usr/bin/time -a -o "$out/meter.tsv" -f 'read\t%e\t%x' timeout 90 taskset -c "$cpu" \
            python3 -B "$here/compare.py" "$d/reads" --read >"$out/read.csv"
        python3 -B "$here/compare.py" "$out/read.csv" --read >"$out/read.txt"
    fi
    bash "$prior/measure.sh" "$d" "$out" "$cpu" daily
fi

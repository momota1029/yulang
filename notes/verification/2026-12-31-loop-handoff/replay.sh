#!/usr/bin/env bash
# Run from a full checkout, giving a new output path and one Linux CPU.
set -euo pipefail
ulimit -c 0
ulimit -s 65536
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
mkdir "$1"
out=$(realpath "$1")
cpu=$2
df -h "$out"
d=$(mktemp -d "$out/work.XXXXXXXX")
cleanup() {
    if [[ $d == "$out"/work.* && ! -L $d ]]; then rm -r -- "$d"; fi
    df -h "$out"
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM
here=$(realpath "$(dirname "$0")")
notes=$here/..
link=$notes/2026-12-29-word-counts/link.sh
first=$notes/2026-12-31-first-traversal
prior=$notes/2026-12-31-pair-traversals
prev=$notes/2026-12-31-branch-rows
export CARGO_TARGET_DIR=$d/target
bin=$CARGO_TARGET_DIR/release
old=$notes/2026-12-31-loop-memory
mkdir "$d/control"
cp "$notes/2026-12-31-call-windows"/daily/*.yu "$notes/2026-12-30-ssa-callbacks"/daily/{bank,log,wordcount}.yu "$d/control/"
python3 -B "$old/cases.py" prepare "$d"
sed -e '/^            p.run_with_args(&mut first,/d' \
    -e 's/let mut first = Vec::new();/let first = fs::read(path.with_extension("out")).unwrap();/' \
    "$notes/2026-12-30-architecture-trials/count.rs" >"$d/count.rs"
sed -e '/for _ in 0\.\.16 {/,/^                }$/d' \
    -e 's/let expected = p.observe(DEPTH).unwrap().0;/let expected = fs::read(path.with_extension("out")).unwrap();/' \
    "$notes/2026-12-31-node-storage/alloc.rs" >"$d/requests.rs"
short=$notes/2026-12-31-short-setup
python3 -B "$here/cases_order.py" prepare "$d"
python3 -B "$prior/prepare.py" "$d/pairs"
for k in base jit; do ln -s "$d/run-cold-$k" "$d/pairs/run-cold-$k"; done
python3 -B "$prev/compare.py" --build-ocaml "$d/pairs"
base=96c7c8550d3d53f95f5ec2c32150b0fccf21e8e4
phase=e43d5a39d6a4dbfb6c0befaac32be88a580ede14
jit=30bbfaafaab9aca4cda8e48805279cb1c194b1df
mkdir "$out/phase"
for name in base phase jit; do
    v=$name
    if [[ $name == phase ]]; then v=jit; out=$out/phase; fi
    mkdir "$d/$name"
    git archive "$base" | tar xf - -C "$d/$name"
    # Exclude the independent front-end commits incorporated at publication.
    if [[ $name != base ]]; then
        git archive "${!name}" -- \
            crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/lanes/stateful{,.rs} \
            crates/yu-core/tests/cps_runtime/local_loops{.rs,/forward.rs} | tar xf - -C "$d/$name"
    fi
    (
        cd "$d/$name"
        if [[ $v == jit ]]; then cargo clean --release --locked -p yu-core -p yu-syntax; fi
        cargo build --release --locked -p yu-core -j5 --features syntax,pdf,jit --lib
    ) >"$out/build-$v.log" 2>&1
    bash "$link" "$d/count.rs" "$bin" "$d/count-$v"
    bash "$link" "$d/requests.rs" "$bin" "$d/requests-$v"
    "$d/requests-$v" "$d/cases/"*.yu >"$out/requests-$v.tsv"
    bash "$notes/2026-12-30-map-and-text/link.sh" "$bin" "$d/run-$v"
    bash "$first/cold-link.sh" "$bin" "$d/run-cold-$v"
    bash "$link" "$here/steps.rs" "$bin" "$d/steps-$v"
    "$d/steps-$v" "$d/cases/"*.yu >"$out/steps-$v.tsv"
    bash "$here/profile.sh" "$d" "$out" "$cpu" "$v"
    if [[ $name == phase ]]; then
        (cd "$d/phase" && bash "$notes/2026-12-31-series-folds/release.sh" "$bin" "$d/tests-jit") >"$out/tests-jit.log"
        bash "$here/measure.sh" "$d" "$out" "$cpu" cold warm daily pairs peers
        bash "$here/measure.sh" "$d" "$out" "$cpu" recheck repeat
        out=$(dirname "$out")
    fi
done
bash "$link" "$here/native.rs" "$bin" "$d/native"
"$d/native" "$d/cases/"*.yu >"$out/native.tsv"
bash "$link" "$notes/2026-12-30-indexed-sums/check.rs" "$bin" "$d/check-jit"
"$d/check-jit" "$d/cases/"*.yu | cut -f1,7 >"$out/answers.tsv"
bash "$link" "$notes/2026-12-30-everyday-integration/depth.rs" "$bin" "$d/depth"
"$d/depth" "$d/cases/"*.yu | cut -f1-3 >"$out/depth.tsv"
python3 -B "$short/windows.py" "$d" "$d/check-jit" >"$out/windows.tsv"
cmp "$out/windows.tsv" "$short/windows.tsv"
python3 -B "$here/versions.py" "$d" "$d/check-jit" >"$out/versions.tsv"
for name in answers versions depth; do cmp "$out/$name.tsv" "$here/$name.tsv"; done
(cd "$d/jit" && bash "$notes/2026-12-31-series-folds/release.sh" "$bin" "$d/tests-jit") >"$out/tests-jit.log"
bash "$here/measure.sh" "$d" "$out" "$cpu" cold warm daily pairs peers
bash "$here/measure.sh" "$d" "$out" "$cpu" recheck repeat
bash "$here/measure.sh" "$d" "$out" "$cpu" reverse reverse_pairs
cat "$out/cold.txt" "$out/warm.txt" "$out/peers.txt"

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
python3 -B "$here/inputs.py" prepare "$d"
mkdir "$out"/{phase,overlay,change,fill} "$d"/{change,fill}
python3 -B "$prior/prepare.py" "$d/pairs"
for k in base jit; do ln -s "$d/run-cold-$k" "$d/pairs/run-cold-$k"; done
python3 -B "$prev/compare.py" --build-ocaml "$d/pairs"
base=dd873763855c7d485c214dc49a87f07f3f64901e
phase=2a935680bdec138f57bc56bf521b2d7bab935cdb
overlay=aa21070923cf3528fa8c8b45b13b50bedf19239b
final=8fe095e6c8eb15fdf90876503e58227f3187cbd8
for name in base phase overlay final; do
    mkdir "$d/$name"
    git archive "$base" | tar xf - -C "$d/$name"
    revision=${!name}
    if [[ $name == final ]]; then
        git archive "$revision" -- \
            crates/yu-core/src/effect/nominal/syntax/script/cps/program/{machine/{bounds.rs,state.rs,lanes/stateful/memory.rs,ssa},value/packed{.rs,/fill.rs}} \
            crates/yu-core/tests/cps_runtime/ssa/memory.rs | tar xf - -C "$d/$name"
    elif [[ $name != base ]]; then
        git archive "$revision" -- \
            crates/yu-core/src/effect/nominal/syntax/script/cps/program/{machine/ssa,value/packed.rs} \
            crates/yu-core/tests/cps_runtime/ssa/memory.rs | tar xf - -C "$d/$name"
    fi
    (
        cd "$d/$name"
        if [[ $name != base ]]; then cargo clean --release --locked -p yu-core -p yu-syntax; fi
        cargo build --release --locked -p yu-core -j5 --features syntax,pdf,jit --lib
    ) >"$out/build-$name.log" 2>&1
    v=jit
    if [[ $name == base ]]; then v=base; fi
    if [[ $name == phase || $name == overlay ]]; then out="$out/$name"; fi
    bash "$link" "$d/count.rs" "$bin" "$d/count-$v"
    bash "$link" "$d/requests.rs" "$bin" "$d/requests-$v"
    "$d/requests-$v" "$d/cases/"*.yu >"$out/requests-$v.tsv"
    bash "$notes/2026-12-30-map-and-text/link.sh" "$bin" "$d/run-$v"
    bash "$first/cold-link.sh" "$bin" "$d/run-cold-$v"
    bash "$link" "$prior/steps.rs" "$bin" "$d/steps-$v"
    "$d/steps-$v" "$d/cases/"*.yu >"$out/steps-$v.tsv"
    bash "$here/profile.sh" "$d" "$out" "$cpu" "$v"
    if [[ $name == phase || $name == overlay ]]; then
        if [[ $name == phase ]]; then
            bash "$here/measure.sh" "$d" "$out" "$cpu" cold warm recheck
            next=change
        else
            bash "$here/measure.sh" "$d" "$out" "$cpu" cold warm daily pairs
            bash "$here/measure.sh" "$d/change" "$out/../change" "$cpu" cold warm
            bash "$here/measure.sh" "$d" "$out" "$cpu" recheck repeat
            next=fill
        fi
        for driver in run run-cold; do
            mv "$d/$driver-jit" "$d/$next/$driver-base"
            ln -s "$d/$driver-jit" "$d/$next/$driver-jit"
        done
        ln -s "$d/cases" "$d/$next/cases"
        out=$(dirname "$out")
    fi
done
bash "$link" "$notes/2026-12-30-indexed-sums/check.rs" "$bin" "$d/check-jit"
"$d/check-jit" "$d/cases/"*.yu | cut -f1,7 >"$out/answers.tsv"
bash "$link" "$notes/2026-12-30-everyday-integration/depth.rs" "$bin" "$d/depth"
"$d/depth" "$d/cases/"*.yu | cut -f1-3 >"$out/depth.tsv"
python3 -B "$here/windows.py" "$d" "$d/check-jit" >"$out/windows.tsv"
cmp "$out/windows.tsv" "$here/windows.tsv"
bash "$here/read.sh" "$d" "$out" "$cpu"
cmp "$out/depth.tsv" "$here/depth.tsv"
cmp "$out/answers.tsv" "$here/answers.tsv"
(cd "$d/final" && bash "$notes/2026-12-31-series-folds/release.sh" "$bin" "$d/tests-jit") >"$out/tests-jit.log"
bash "$here/measure.sh" "$d" "$out" "$cpu" cold warm daily pairs
bash "$here/measure.sh" "$d/fill" "$out/fill" "$cpu" cold warm
bash "$here/measure.sh" "$d" "$out" "$cpu" recheck repeat
cat "$out/cold.txt" "$out/warm.txt"

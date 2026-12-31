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
hand=$notes/2026-12-31-loop-handoff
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
python3 -B "$here/cases_multi.py" prepare "$d"
mkdir -p "$d/effects/cases"
cp "$d/cases"/suspend.{yu,out} "$d/effects/cases/"
for k in base jit; do ln -s "$d/run-$k" "$d/effects/run-$k"; done
python3 -B "$here/effects.py" "$d/effects" prepare
base=47accbe3dd989304267f1e31171986b6aefb69b3
phase=20373bdbffdca5b15d4bce7f99e55e1d78e8e248
reuse=fac77dde56e6dc0e0d84aa7b7fec833ee8f59ae9
jit=036f8af2a52d24f6565dc1c29abf487c4d1088b1
mkdir "$out/phase" "$out/reuse"
for name in base phase reuse jit; do
    v=$name
    if [[ $name == phase || $name == reuse ]]; then v=jit; out=$out/$name; fi
    mkdir "$d/$name"
    git archive "$base" | tar xf - -C "$d/$name"
    if [[ $name != base ]]; then
        program=crates/yu-core/src/effect/nominal/syntax/script/cps/program
        git archive "${!name}" -- \
            "$program"/machine/{bounds,ssa}.rs "$program"/machine/lanes/stateful{,.rs} \
            "$program"/value/packed/fill.rs "$program"/real/lower/loops.rs \
            crates/yu-core/tests/cps_runtime/local_loops{.rs,/ordered.rs} | tar xf - -C "$d/$name"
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
    bash "$link" "$hand/steps.rs" "$bin" "$d/steps-$v"
    "$d/steps-$v" "$d/cases/"*.yu >"$out/steps-$v.tsv"
    bash "$here/profile.sh" "$d" "$out" "$cpu" "$v"
    if [[ $name != phase ]]; then
        "$d/steps-$v" "$d/effects/cases/"*.yu >"$out/effects-$v.tsv"
    fi
    if [[ $name == base ]]; then continue; fi
    bash "$link" "$hand/native.rs" "$bin" "$d/native"
    "$d/native" "$d/cases/"*.yu >"$out/native.tsv"
    bash "$link" "$notes/2026-12-30-indexed-sums/check.rs" "$bin" "$d/check-jit"
    "$d/check-jit" "$d/cases/"*.yu | cut -f1,7 >"$out/answers.tsv"
    bash "$link" "$notes/2026-12-30-everyday-integration/depth.rs" "$bin" "$d/depth"
    "$d/depth" "$d/cases/"*.yu | cut -f1-3 >"$out/depth.tsv"
    python3 -B "$short/windows.py" "$d/$name" "$d/check-jit" >"$out/windows.tsv"
    cmp "$out/windows.tsv" "$short/windows.tsv"
    python3 -B "$hand/versions.py" "$d/$name" "$d/check-jit" >"$out/versions.tsv"
    cmp "$out/versions.tsv" "$hand/versions.tsv"
    python3 -B "$here/prefixes.py" "$d/$name" "$d/check-jit" >"$out/prefixes.tsv"
    for table in answers depth prefixes; do cmp "$out/$table.tsv" "$here/$table.tsv"; done
    (cd "$d/$name" && bash "$notes/2026-12-31-series-folds/release.sh" "$bin" "$d/tests-jit") >"$out/tests-jit.log"
    bash "$here/measure.sh" "$d" "$out" "$cpu" cold warm daily peers
    bash "$here/measure.sh" "$d" "$out" "$cpu" recheck repeat
    if [[ $name != phase ]]; then
        "$d/check-jit" "$d/effects/cases/"*.yu | cut -f1,7 >"$out/effects-answers.tsv"
        cmp "$out/effects-answers.tsv" "$here/effects-answers.tsv"
        bash "$here/measure.sh" "$d" "$out" "$cpu" effects
    fi
    if [[ $name == phase || $name == reuse ]]; then out=$(dirname "$out"); fi
done
mkdir "$out/second"
bash "$here/measure.sh" "$d" "$out/second" "$cpu" daily peers effects
cat "$out/cold.txt" "$out/warm.txt" "$out/peers.txt"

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
ordered=$notes/2026-12-31-ordered-stores
resumed=$notes/2026-12-31-resumed-loops
dense=$notes/2026-12-31-dense-requests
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
python3 -B "$ordered/cases_multi.py" prepare "$d"
mkdir -p "$d/effects/cases"
cp "$d/cases"/suspend.{yu,out} "$d/effects/cases/"
for k in base jit; do ln -s "$d/run-$k" "$d/effects/run-$k"; done
python3 -B "$ordered/effects.py" "$d/effects" prepare
bash "$resumed/prepare.sh" "$d"
python3 -B "$dense/dense.py" prepare "$d/dense"
for v in base jit cold-base cold-jit; do ln -s "$d/run-$v" "$d/dense/run-$v"; done
bash "$dense/peers.sh" "$d"
python3 -B "$here/reentry.py" prepare "$d/reentry"
for v in base jit; do ln -s "$d/run-$v" "$d/reentry/run-$v"; done
cp "$notes/2026-12-31-node-storage/alloc.rs" "$d/hot.rs"
base=4fc75955af48dbd53f7601265dba301d1c4c0f4f
initial=8b4f8d72b16d9796b1db33046ce5bd86463a6a98
jit=7e73239068a0b931116a4d5e82805333748b9ec2
mkdir "$out/initial"
for name in base initial jit; do
    v=$name
    dest=$out
    if [[ $name == initial ]]; then v=jit; dest=$out/initial; fi
    mkdir "$d/$name"
    git archive "$base" | tar xf - -C "$d/$name"
    if [[ $name != base ]]; then
        machine=crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine
        git archive "${!name}" -- \
            "${machine%/*}.rs" "$machine".rs "$machine"/{bounds,lanes}.rs \
            "$machine"/lanes/{cycles/range,stateful,stateful/lower,stateful/resume,stateful/entry,stateful/entry/tests}.rs \
            "$machine"/ssa/{memory,lower}.rs "${machine%/*}/real/"{lower,lower/loops}.rs \
            crates/yu-core/tests/cps_runtime/local_loops{.rs,/entry.rs} | tar xf - -C "$d/$name"
    fi
    (
        cd "$d/$name"
        if [[ $v == jit ]]; then cargo clean --release --locked -p yu-core -p yu-syntax; fi
        cargo build --release --locked -p yu-core -j5 --features syntax,pdf,jit --lib
    ) >"$out/build-$name.log" 2>&1
    bash "$notes/2026-12-30-map-and-text/link.sh" "$bin" "$d/run-$v"
    bash "$first/cold-link.sh" "$bin" "$d/run-cold-$v"
    bash "$link" "$d/count.rs" "$bin" "$d/count-$v"
    bash "$here/inspect.sh" "$d" "$dest" "$cpu" "$v"
    bash "$dense/short.sh" "$d" "$dest" "$cpu" "$v"
    bash "$link" "$d/hot.rs" "$bin" "$d/hot-$v"
    "$d/hot-$v" "$d/cases/"*.yu >"$dest/hot-$v.tsv"
    bash "$link" "$d/requests.rs" "$bin" "$d/requests-$v"
    bash "$link" "$hand/steps.rs" "$bin" "$d/steps-$v"
    "$d/steps-$v" "$d/dense/cases/"*.yu >"$dest/dense-$v.tsv"
    bash "$link" "$resumed/resumed.rs" "$bin" "$d/resumed-$v"
    "$d/resumed-$v" "$d/branches/cases/"*.yu "$d/effects/cases/"once*.yu >"$dest/resumed-$v.tsv"
    "$d/requests-$v" "$d/cases/"*.yu >"$dest/requests-$v.tsv"
    "$d/steps-$v" "$d/cases/"*.yu >"$dest/steps-$v.tsv"
    "$d/steps-$v" "$d/reentry/cases/"*.yu >"$dest/sites-$v.tsv"
    if [[ $name == base ]]; then continue; fi
    bash "$link" "$notes/2026-12-30-indexed-sums/check.rs" "$bin" "$d/check-jit"
    bash "$link" "$notes/2026-12-30-everyday-integration/depth.rs" "$bin" "$d/depth"
    "$d/check-jit" "$d/cases/"*.yu | cut -f1,7 >"$dest/answers.tsv"
    "$d/depth" "$d/cases/"*.yu | cut -f1-3 >"$dest/depth.tsv"
    for kind in branches effects dense reentry; do
        "$d/check-jit" "$d/$kind/cases/"*.yu | cut -f1,7 >"$dest/$kind-answers.tsv"
    done
    python3 -B "$short/windows.py" "$d/$name" "$d/check-jit" >"$dest/windows.tsv"
    python3 -B "$hand/versions.py" "$d/$name" "$d/check-jit" >"$dest/versions.tsv"
    python3 -B "$ordered/prefixes.py" "$d/$name" "$d/check-jit" >"$dest/prefixes.tsv"
    python3 -B "$resumed/shots.py" "$d/$name" "$d/check-jit" >"$dest/shots.tsv"
    python3 -B "$dense/versions.py" "$d/$name" "$d/check-jit" >"$dest/reads.tsv"
    cmp "$dest/windows.tsv" "$short/windows.tsv"
    cmp "$dest/versions.tsv" "$hand/versions.tsv"
    for t in answers depth prefixes effects-answers; do cmp "$dest/$t.tsv" "$ordered/$t.tsv"; done
    for t in branches-answers shots; do cmp "$dest/$t.tsv" "$resumed/$t.tsv"; done
    for t in dense-answers reads; do cmp "$dest/$t.tsv" "$dense/$t.tsv"; done
    cmp "$dest/reentry-answers.tsv" "$here/reentry-answers.tsv"
    (cd "$d/$name" && bash "$notes/2026-12-31-series-folds/release.sh" "$bin" "$d/tests-jit") >"$dest/tests-jit.log"
    mkdir "$dest/second"
    bash "$here/measure.sh" "$d" "$dest" "$cpu" reentry cold warm branches dense fresh first effects daily
    bash "$here/measure.sh" "$d" "$dest/second" "$cpu" daily effects first fresh dense branches warm cold reentry
done
mkdir "$out/recheck"
bash "$here/measure.sh" "$d" "$out/recheck" "$cpu" cold warm reentry daily
bash "$here/controls.sh" "$d" "$out" "$cpu"
cat "$out/warm.txt" "$out/reentry.txt" "$out/cold.txt"

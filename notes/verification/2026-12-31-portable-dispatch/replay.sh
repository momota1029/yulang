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
entry=$notes/2026-12-31-short-entry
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
python3 -B "$entry/reentry.py" prepare "$d/reentry"
for v in base jit; do ln -s "$d/run-$v" "$d/reentry/run-$v"; done
cp "$notes/2026-12-31-node-storage/alloc.rs" "$d/hot.rs"
python3 -B "$here/paths.py" prepare "$d/paths"
sed 's/for _ in 0\.\.16 {/for _ in 0..111 {/' "$hand/steps.rs" >"$d/after.rs"
mkdir "$d/plain" "$out/jit" "$out/plain"
bash "$here/layout.sh" "$d"
base=5594b3322169d355a2f11c9311c50f3ce089121e
initial=d55f548882050fd07d0babe7ccd92e68153bcb45
final=184cbc5b01e421a6436148ad6ff1b3a4e2270b44
case ${3:-final} in
    initial) jit=$initial ;;
    final) jit=$final ;;
    *) exit 2 ;;
esac
for v in base jit; do
    mkdir "$d/$v"
    git archive "$base" | tar xf - -C "$d/$v"
    if [[ $v == jit ]]; then
        ssa=crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/ssa
        git archive "$jit" -- "$ssa.rs" "$ssa/lower.rs" "$ssa/portable.rs" \
            "$ssa/portable/fuse.rs" "$ssa/portable/fuse/tests.rs" | tar xf - -C "$d/$v"
    fi
done
for mode in jit plain; do
    feature=syntax,pdf
    root=$d/plain
    dest=$out/plain
    if [[ $mode == jit ]]; then feature+=,jit; root=$d; dest=$out; fi
    export CARGO_TARGET_DIR=$root/target
    bin=$CARGO_TARGET_DIR/release
    for name in base jit; do
        v=$name
        (
            cd "$d/$name"
            if [[ $v == jit ]]; then cargo clean --release --locked -p yu-core -p yu-syntax; fi
            cargo build --release --locked -p yu-core -j4 --features "$feature" --lib
        ) >"$out/build-$mode-$name.log" 2>&1
        bash "$notes/2026-12-30-map-and-text/link.sh" "$bin" "$root/run-$v"
        bash "$first/cold-link.sh" "$bin" "$root/run-cold-$v"
        bash "$link" "$d/after.rs" "$bin" "$root/after-$v"
        "$root/after-$v" "$d/paths/cases/"*.yu >"$dest/after-$v.tsv"
        if [[ $mode == plain ]]; then continue; fi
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
        cmp "$dest/reentry-answers.tsv" "$entry/reentry-answers.tsv"
        (cd "$d/$name" && bash "$notes/2026-12-31-series-folds/release.sh" "$bin" "$d/tests-jit") >"$dest/tests-jit.log"
        "$d/check-jit" "$d/paths/cases/"*.yu | cut -f1,7 >"$dest/path-answers.tsv"
        python3 -B "$here/guards.py" "$d" "$d/check-jit" >"$dest/guards.tsv"
        for t in path-answers guards; do cmp "$dest/$t.tsv" "$here/$t.tsv"; done
    done
    cmp "$dest/after-base.tsv" "$dest/after-jit.tsv"
done
for t in steps dense resumed; do cmp "$out/$t-base.tsv" "$out/$t-jit.tsv"; done
bash "$here/compare.sh" "$d" "$out/jit" "$cpu" forward
bash "$here/compare.sh" "$d/plain" "$out/plain" "$cpu" forward
bash "$here/compare.sh" "$d/plain" "$out/plain" "$cpu" reverse
bash "$here/compare.sh" "$d" "$out/jit" "$cpu" reverse
mkdir "$out/"{jit,plain}/third
bash "$here/measure.sh" "$d" "$out/jit/third" "$cpu" cold paths first dense warm
bash "$here/measure.sh" "$d/plain" "$out/plain/third" "$cpu" warm dense first paths cold
cat "$out"/{jit,plain}/paths.txt
python3 -B "$here/report.py" "$out" >"$out/summary.tsv"
if [[ ${3:-final} == final && -n ${4:-} ]]; then
    mkdir "$out/"{jit,plain}/other
    bash "$here/measure.sh" "$d/plain" "$out/plain/other" "$4" first cold
    bash "$here/measure.sh" "$d" "$out/jit/other" "$4" cold first
fi

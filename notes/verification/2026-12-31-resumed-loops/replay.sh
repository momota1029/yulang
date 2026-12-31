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
bash "$here/prepare.sh" "$d"
# Keep unrelated concurrent changes out of all three builds.
base=4dbfb9630f3f7ef3daddfcff360a0bfaf045a8e2
initial=1e07434ee5f2423ec4639968a2875c08fdce592b
jit=a9b8b9c9479a5929b5c9c00d5f807121180dfa4c
mkdir "$out/initial" "$out/second"
for name in base initial jit; do
    v=$name
    if [[ $name == initial ]]; then v=jit; fi
    mkdir "$d/$name"
    git archive "$base" | tar xf - -C "$d/$name"
    if [[ $name != base ]]; then
        program=crates/yu-core/src/effect/nominal/syntax/script/cps/program
        git archive "${!name}" -- \
            "$program".rs "$program"/machine.rs "$program"/machine/{calls,evidence}.rs \
            "$program"/machine/lanes/stateful{.rs,/resume.rs,/native.rs,/native/table/tests.rs} \
            crates/yu-core/tests/cps_runtime/local_loops{.rs,/ordered.rs,/resumed.rs} |
            tar xf - -C "$d/$name"
    fi
    (
        cd "$d/$name"
        if [[ $v == jit ]]; then cargo clean --release --locked -p yu-core -p yu-syntax; fi
        cargo build --release --locked -p yu-core -j5 --features syntax,pdf,jit --lib
    ) >"$out/build-$name.log" 2>&1
    bash "$notes/2026-12-30-map-and-text/link.sh" "$bin" "$d/run-$v"
    if [[ $v == jit ]]; then
        destination=$out
        if [[ $name == initial ]]; then destination=$out/initial; fi
        bash "$link" "$here/resumed.rs" "$bin" "$d/resumed"
        "$d/resumed" "$d/branches/cases/"*.yu "$d/effects/cases/"once*.yu >"$destination/resumed.tsv"
        if [[ $name == initial ]]; then
            bash "$here/measure.sh" "$d" "$destination" "$cpu" branches
            continue
        fi
    fi
    bash "$first/cold-link.sh" "$bin" "$d/run-cold-$v"
    bash "$link" "$d/count.rs" "$bin" "$d/count-$v"
    bash "$here/profile.sh" "$d" "$out" "$cpu" "$v"
    bash "$link" "$d/requests.rs" "$bin" "$d/requests-$v"
    "$d/requests-$v" "$d/cases/"*.yu >"$out/requests-$v.tsv"
    bash "$link" "$hand/steps.rs" "$bin" "$d/steps-$v"
    for kind in branches effects; do
        "$d/steps-$v" "$d/$kind/cases/"*.yu >"$out/$kind-$v.tsv"
    done
    "$d/steps-$v" "$d/cases/"*.yu >"$out/steps-$v.tsv"
done

bash "$link" "$notes/2026-12-30-indexed-sums/check.rs" "$bin" "$d/check-jit"
bash "$link" "$notes/2026-12-30-everyday-integration/depth.rs" "$bin" "$d/depth"
"$d/check-jit" "$d/cases/"*.yu | cut -f1,7 >"$out/answers.tsv"
"$d/depth" "$d/cases/"*.yu | cut -f1-3 >"$out/depth.tsv"
for kind in branches effects; do
    "$d/check-jit" "$d/$kind/cases/"*.yu | cut -f1,7 >"$out/$kind-answers.tsv"
done
python3 -B "$short/windows.py" "$d" "$d/check-jit" >"$out/windows.tsv"
python3 -B "$hand/versions.py" "$d" "$d/check-jit" >"$out/versions.tsv"
python3 -B "$ordered/prefixes.py" "$d" "$d/check-jit" >"$out/prefixes.tsv"
python3 -B "$here/shots.py" "$d" "$d/check-jit" >"$out/shots.tsv"
cmp "$out/windows.tsv" "$short/windows.tsv"
cmp "$out/versions.tsv" "$hand/versions.tsv"
for table in answers depth prefixes effects-answers; do cmp "$out/$table.tsv" "$ordered/$table.tsv"; done
for table in branches-answers shots; do cmp "$out/$table.tsv" "$here/$table.tsv"; done
(cd "$d/jit" && bash "$notes/2026-12-31-series-folds/release.sh" "$bin" "$d/tests-jit") >"$out/tests-jit.log"
bash "$here/measure.sh" "$d" "$out" "$cpu" branches fresh effects peers cold warm daily
bash "$here/measure.sh" "$d" "$out/second" "$cpu" daily warm cold peers effects fresh branches
cat "$out/branches.txt" "$out/peers.txt"

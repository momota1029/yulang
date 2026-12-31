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
mkdir "$d/control"
cp "$notes/2026-12-31-call-windows"/daily/*.yu "$notes/2026-12-30-ssa-callbacks"/daily/{bank,log,wordcount}.yu "$d/control/"
python3 -B "$here/cases.py" prepare "$d"
python3 -B "$prior/prepare.py" "$d/pairs"
for k in base jit; do ln -s "$d/run-cold-$k" "$d/pairs/run-cold-$k"; done
python3 -B "$prev/compare.py" --build-ocaml "$d/pairs"
rustc -O --edition 2024 "$notes/2026-12-30-small-iterators/maze.rs" -o "$d/rust"
case ${3:-final} in
    first) revision=b3715e2643a3ec152402b0a3a0d393d1b483e7f8 ;;
    final) revision=75364c9a542cf80143b00810f3d7d533359eeb31 ;;
    *) echo "choose first or final" >&2; exit 2 ;;
esac
# Replay only the measured evaluator/test changes over the baseline.
for v in base jit; do
    mkdir "$d/$v"
    git archive c77b04fd82b360a071a209ee658df56314f45e03 | tar xf - -C "$d/$v"
    if [[ $v == jit ]]; then
        git archive "$revision" -- \
            crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/{ssa.rs,ssa} \
            crates/yu-core/tests/cps_runtime/{ssa.rs,ssa/memory.rs} | tar xf - -C "$d/$v"
    fi
    (
        cd "$d/$v"
        if [[ $v == jit ]]; then cargo clean --release --locked -p yu-core -p yu-syntax; fi
        cargo build --release --locked -p yu-core -j4 --features syntax,pdf,jit --lib
    ) >"$out/build-$v.log" 2>&1
    bash "$notes/2026-12-30-map-and-text/link.sh" "$bin" "$d/run-$v"
    bash "$first/cold-link.sh" "$bin" "$d/run-cold-$v"
    bash "$link" "$notes/2026-12-30-architecture-trials/count.rs" "$bin" "$d/count-$v"
    bash "$link" "$prior/steps.rs" "$bin" "$d/steps-$v"
    if [[ $v == base ]]; then "$d/steps-base" "$d/cases/"*.yu >"$out/steps-base.tsv"; fi
done
bash "$link" "$notes/2026-12-30-indexed-sums/check.rs" "$bin" "$d/check-jit"
"$d/steps-jit" "$d/cases/"*.yu >"$out/steps-jit.tsv"
"$d/check-jit" "$d/cases/"*.yu | cut -f1,7 >"$out/answers.tsv"
bash "$link" "$notes/2026-12-30-everyday-integration/depth.rs" "$bin" "$d/depth"
"$d/depth" "$d/cases/"*.yu | cut -f1-3 >"$out/depth.tsv"
cmp "$here/answers.tsv" "$out/answers.tsv"
cmp "$here/depth.tsv" "$out/depth.tsv"
(cd "$d/jit" && bash "$notes/2026-12-31-series-folds/release.sh" "$bin" "$d/tests-jit") >"$out/tests-jit.log"
printf 'case\tversion\tsecond_run\n' >"$out/counts.tsv"
tasks=(bfs queue reply)
if [[ ${3:-final} != first ]]; then tasks+=(bound); fi
for v in base jit; do
    for task in "${tasks[@]}"; do
        log=$d/$task-$v
        timeout 110 taskset -c "$cpu" valgrind --quiet --tool=callgrind \
            --callgrind-out-file="$log.ir" "$d/count-$v" "$d/cases/$task.yu" >"$log.answer"
        cmp "$log.answer" "$d/cases/$task.out"
        callgrind_annotate --inclusive=yes --tree=calling --auto=no --threshold=100 "$log.ir" >"$log.txt"
        n=$(awk '/ \* .*:count::measured::/ {gsub(",","",$1);print $1}' "$log.txt")
        [[ "$n" =~ ^[0-9]+$ ]]
        printf '%s\t%s\t%s\n' "$task" "$v" "$n" >>"$out/counts.tsv"
    done
done
bash "$here/measure.sh" "$d" "$out" "$cpu" "${3:-final}"
cat "$out"/{cold,warm,peers,daily}.txt "$out/meter.tsv"

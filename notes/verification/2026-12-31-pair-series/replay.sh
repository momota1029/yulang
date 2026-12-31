#!/usr/bin/env bash
# Run in a full Git checkout. Supply a new directory and a logical Linux CPU.
set -euo pipefail
ulimit -c 0
ulimit -s 65536
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
here=$(realpath "$(dirname "$0")")
notes=$here/..
cpu=$2
mkdir "$1"
out=$(realpath "$1")
df -h "$out"
d=$(mktemp -d "$out/work.XXXXXXXX")
cleanup() {
    if [[ $d == "$out"/work.* && ! -L $d ]]; then rm -r -- "$d"; fi
    df -h "$out"
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM
export CARGO_TARGET_DIR=$d/target
bin=$CARGO_TARGET_DIR/release
link=$notes/2026-12-29-word-counts/link.sh
first=$notes/2026-12-31-first-traversal
prior=$notes/2026-12-31-pair-traversals
prev=$notes/2026-12-31-branch-rows
mkdir "$d/control" "$d/diag"
cp "$notes/2026-12-31-call-windows"/daily/*.yu "$notes/2026-12-30-ssa-callbacks"/daily/{bank,log,wordcount}.yu "$d/control/"
python3 -B "$prior/prepare.py" "$d"
python3 -B "$prior/paths.py" "$d/extra" --prepare
python3 -B "$first/rows.py" "$d/rows" --prepare
python3 -B "$prev/branches.py" "$d/branches" --prepare
python3 -B "$prev/compare.py" --build-ocaml "$d"
cp "$prior/peer.ml" "$d/"
(cd "$d" && ocamlopt -I +unix unix.cmxa peer.ml -o run-ocaml)
echo 24360 >"$d/control/bfs.out"
# The strict statistics driver does not resolve the unused time import.
sed '1d' "$d/control/bfs.yu" >"$d/diag/bfs.yu"
cp "$d/control/bfs.out" "$d/diag/"
cp "$d/cases/scan."* "$d/diag/"
head -1 "$d/diag/scan.yu" >"$d/diag/produce.yu"
echo 'say: builtin::length xs' >>"$d/diag/produce.yu"
cp "$d/extra/cases/generate.yu" "$d/diag/linear.yu"
for i in linear produce; do echo 4096 >"$d/diag/$i.out"; done
sed "s|^here=.*|here=$here|;s/cold.rs/probe.rs/" "$first/cold-link.sh" >"$d/probe.sh"

base=ee31022c3bebdd9d17a9d8f701de501441f54020
suite=e8ca5facfaf50c3e98d60d4d2fb1e8b4df025a33
restore() {
    local ref=$1 src=$d/$v
    local p=crates/yu-core/src/effect/nominal/syntax/script/cps/program
    mkdir "$src"
    git archive "$base" | tar xf - -C "$src"
    if [[ $v == base ]]; then return; fi
    # Exclude the concurrent front-end changes from both comparisons.
    git archive "$ref" -- "$p.rs" "$p"/{machine,machine.rs,value,value.rs} | tar xf - -C "$src"
    git archive "$suite" -- crates/yu-core/tests/cps_runtime/ssa/pairs.rs | tar xf - -C "$src"
}
build() {
    local ref=$1 src=$d/$v
    restore "$ref"
    if [[ $v != base ]]; then
        cargo clean --release --locked -p yu-core --manifest-path "$src/Cargo.toml"
    fi
    cargo build --release --locked -p yu-core -j4 --features syntax,pdf,jit --lib \
        --manifest-path "$src/Cargo.toml" >"$out/build-$v.log" 2>&1
    bash "$notes/2026-12-30-map-and-text/link.sh" "$bin" "$d/run-$v"
    bash "$first/cold-link.sh" "$bin" "$d/run-cold-$v"
    bash "$d/probe.sh" "$bin" "$d/probe-$v"
}
inspect() {
    bash "$link" "$notes/2026-12-30-indexed-sums/check.rs" "$bin" "$d/check-$v"
    bash "$link" "$prior/steps.rs" "$bin" "$d/steps-$v"
    "$d/check-$v" "$d/cases/"*.yu "$d/small/"*.yu |cut -f1,7 |cmp - "$prior/answers.tsv"
    "$d/check-$v" "$d/extra/cases/"*.yu |cut -f1,7 |cmp - "$prior/extra.tsv"
    "$d/check-$v" "$d/rows/cases/"*.yu |cut -f1,7 |cmp - "$first/answers.tsv"
    "$d/check-$v" "$d/branches/cases/"*.yu "$d/branches/small/"*.yu |cut -f1,7 |cmp - "$prev/answers.tsv"
    "$d/steps-$v" "$d/diag/bfs.yu" "$d/cases/"*.yu "$d/branches/cases/"*.yu >"$out/steps-$v.tsv"
    bash "$link" "$notes/2026-12-30-architecture-trials/count.rs" "$bin" "$d/count-$v"
    local log=$d/bfs-$v
    timeout 110 taskset -c "$cpu" valgrind --quiet --tool=callgrind --callgrind-out-file="$log.ir" \
        "$d/count-$v" "$d/control/bfs.yu" >"$log.answer"
    cmp "$log.answer" "$d/control/bfs.out"
    callgrind_annotate --inclusive=yes --tree=calling --auto=no --threshold=99 "$log.ir" >"$log.txt"
    python3 -B "$here/counts.py" "$log.txt" >"$out/bfs-$v.txt"
}
for v in base compact jit; do
    case $v in
        base) build "$base" ;;
        compact) build e9e12e3c0397b7dc2d38fabb1f355d96a0cdf9fe ;;
        jit) build e8ca5facfaf50c3e98d60d4d2fb1e8b4df025a33 ;;
    esac
    (cd "$d/diag"
    for i in 1 2 3; do
        /usr/bin/time -a -o "$out/meter.tsv" -f "$v-$i\t%e\t%x" timeout 60 \
            taskset -c "$cpu" "$d/probe-$v" >"$out/$v-$i.csv"
    done)
    if [[ $v != compact ]]; then inspect; fi
    if [[ $v != base ]]; then
        (cd "$d/$v" && bash "$notes/2026-12-31-jit-creation/release.sh" "$bin" "$d/tests-$v") >"$out/tests-$v.log"
    fi
    if [[ $v == compact ]]; then
        mkdir "$out/middle"
        bash "$here/measure.sh" "$d" "$out/middle" "$cpu" compact
    fi
done
bash "$link" "$here/heat.rs" "$bin" "$d/heat"
"$d/heat" "$d/diag/produce.yu" >"$out/heat.tsv"
python3 -B "$here/probe.py" "$out" base compact jit >"$out/probe.txt"
bash "$link" "$notes/2026-12-30-everyday-integration/depth.rs" "$bin" "$d/depth"
"$d/depth" "$d/branches/cases/"*.yu "$d/branches/small/"*.yu "$d/rows/cases/"*.yu "$d/cases/"*.yu |cut -f1-3 >"$out/depth.tsv"
cmp "$prev/depth.tsv" "$out/depth.tsv"
sed -e '/for _ in 0\.\.16 {/,/^                }$/d' \
    -e 's/let expected = p.observe(DEPTH).unwrap().0;/let expected = fs::read(path.with_extension("out")).unwrap();/' \
    "$notes/2026-12-31-node-storage/alloc.rs" >"$d/requests.rs"
bash "$link" "$d/requests.rs" "$bin" "$d/requests"
/usr/bin/time -o "$out/meter.tsv" -a -f 'requests\t%e\t%x' timeout 90 taskset -c "$cpu" "$d/requests" \
    "$d/diag/"{linear,produce,scan}.yu "$d/cases/"{branch,repeat,remap,slice}.yu "$d/control/bfs.yu" >"$out/requests.tsv"
/usr/bin/time -a -o "$out/meter.tsv" -f "revisit\t%e\t%x" timeout 90 taskset -c "$cpu" python3 -B "$here/revisit.py" "$d" >"$out/revisit.csv"
python3 -B "$here/revisit.py" "$out/revisit.csv" >"$out/revisit.txt"
bash "$here/measure.sh" "$d" "$out" "$cpu" final
mkdir "$out/recheck"
bash "$here/measure.sh" "$d" "$out/recheck" "$cpu" recheck
/usr/bin/time -a -o "$out/meter.tsv" -f "producer\t%e\t%x" timeout 90 taskset -c "$cpu" python3 -B "$here/producer.py" "$d" >"$out/producer.csv"
python3 -B "$here/producer.py" "$out/producer.csv" >"$out/producer.txt"

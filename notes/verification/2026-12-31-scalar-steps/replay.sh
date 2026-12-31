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
python3 -B "$prior/prepare.py" "$d"
python3 -B "$prior/paths.py" "$d/extra" --prepare
python3 -B "$first/rows.py" "$d/rows" --prepare
python3 -B "$prev/branches.py" "$d/branches" --prepare
python3 -B "$prev/compare.py" --build-ocaml "$d"
cp "$prior/peer.ml" "$d/"
(cd "$d" && ocamlopt -I +unix unix.cmxa peer.ml -o run-ocaml)

case ${3:-final} in
    first) revision=679b82c0e51eecc010f327d52dfdac727db645db ;;
    final) revision=e4b032294d07ed6c14a7b2733d32ea4545cc51f3 ;;
    *) echo "choose first or final" >&2; exit 2 ;;
esac
# The measured worktree predates the unrelated Yumark merge. Keep all
# other files at that base, including the frontend and standard library.
for v in base jit; do
    mkdir "$d/$v"
    git archive ba6166f1d98d8eca57b0be2e216066ff6489cdf5 | tar xf - -C "$d/$v"
    if [[ $v == jit ]]; then
        git archive "$revision" -- \
            crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/ssa \
            crates/yu-core/tests/cps_runtime/ssa/pairs.rs | tar xf - -C "$d/$v"
    fi
    (
        cd "$d/$v"
        if [[ $v == jit ]]; then cargo clean --release --locked -p yu-core -p yu-syntax; fi
        cargo build --release --locked -p yu-core -j4 --features syntax,pdf,jit --lib
    ) >"$out/build-$v.log" 2>&1
    bash "$notes/2026-12-30-map-and-text/link.sh" "$bin" "$d/run-$v"
    bash "$first/cold-link.sh" "$bin" "$d/run-cold-$v"
    bash "$link" "$notes/2026-12-30-architecture-trials/count.rs" "$bin" "$d/count-$v"
    for task in branch divide scan repeat captured negative; do
        log=$d/$task-$v
        timeout 110 taskset -c "$cpu" valgrind --quiet --tool=callgrind --callgrind-out-file="$log.ir" \
            "$d/count-$v" "$d/cases/$task.yu" >"$log.answer"
        cmp "$log.answer" "$d/cases/$task.out"
        callgrind_annotate --inclusive=yes --tree=calling --auto=no --threshold=100 "$log.ir" >"$log.txt"
    done
done

python3 -B "$here/counts.py" "$d" >"$out/counts.tsv"
bash "$link" "$notes/2026-12-30-indexed-sums/check.rs" "$bin" "$d/check-jit"
bash "$link" "$prior/steps.rs" "$bin" "$d/steps-jit"
"$d/check-jit" "$d/cases/"*.yu "$d/small/"*.yu |cut -f1,7 |cmp - "$prior/answers.tsv"
"$d/check-jit" "$d/extra/cases/"*.yu |cut -f1,7 |cmp - "$prior/extra.tsv"
"$d/check-jit" "$d/rows/cases/"*.yu |cut -f1,7 |cmp - "$first/answers.tsv"
"$d/check-jit" "$d/branches/cases/"*.yu "$d/branches/small/"*.yu |cut -f1,7 |cmp - "$prev/answers.tsv"
echo '62 answers match'
python3 -B "$here/matrix.py" "$d/check-jit" >"$out/matrix.tsv"
cmp "$here/matrix.tsv" "$out/matrix.tsv"
"$d/steps-jit" "$d/cases/"*.yu >"$out/steps.tsv"
bash "$link" "$notes/2026-12-30-everyday-integration/depth.rs" "$bin" "$d/depth"
"$d/depth" "$d/branches/cases/"*.yu "$d/branches/small/"*.yu "$d/rows/cases/"*.yu "$d/cases/"*.yu |cut -f1-3 >"$out/depth.tsv"
cmp "$prev/depth.tsv" "$out/depth.tsv"
echo 'depth matches'
(cd "$d/jit" && bash "$notes/2026-12-31-series-folds/release.sh" "$bin" "$d/tests-jit") >"$out/tests-jit.log"
sed -e '/for _ in 0\.\.16 {/,/^                }$/d' \
    -e 's/let expected = p.observe(DEPTH).unwrap().0;/let expected = fs::read(path.with_extension("out")).unwrap();/' \
    "$notes/2026-12-31-node-storage/alloc.rs" >"$d/requests.rs"
bash "$link" "$d/requests.rs" "$bin" "$d/requests"
timeout 90 taskset -c "$cpu" "$d/requests" "$d/cases/"*.yu >"$out/requests.tsv"

compare() {
    local label=$1 script=$2
    /usr/bin/time -a -o "$out/meter.tsv" -f "$label\t%e\t%x" timeout 160 \
        taskset -c "$cpu" python3 -B "$script" "$d" >"$out/$label.csv"
    python3 -B "$script" "$out/$label.csv" >"$out/$label.txt"
    rg '^(ns (geomean|branch|divide) |(branch|divide) )' "$out/$label.txt"
}
compare cold "$prev/compare.py"
compare warm "$prior/compare.py"
bash "$notes/2026-12-31-tree-updates/measure.sh" "$d" "$out" "$cpu" daily >/dev/null
compare recheck "$prev/compare.py"
/usr/bin/time -a -o "$out/meter.tsv" -f 'control\t%e\t%x' timeout 160 \
    taskset -c "$cpu" python3 -B "$here/control.py" "$d" >"$out/control.csv"
python3 -B "$here/control.py" "$out/control.csv" >"$out/control.txt"
cat "$out/control.txt"
if [[ ${3:-final} == first ]]; then
    cc -fPIC -shared -O2 -o "$d/minor.so" "$here/minor.c" -ldl
    /usr/bin/time -a -o "$out/meter.tsv" -f 'faults\t%e\t%x' timeout 100 taskset -c "$cpu" python3 -B "$here/faults.py" "$d" >"$out/faults.csv"
    python3 -B "$here/faults.py" "$out/faults.csv" >"$out/faults.txt"
    cat "$out/faults.txt"
fi
cat "$out/meter.tsv"

# From the checkout root, using a clean temporary directory.
set -euo pipefail
: "${EXAMPLES:?absolute path to the original comparisons}"
v=$PWD/notes/verification
d=$v/2026-12-30-list-recursion
base=$v/2026-12-29-word-counts
cross=$v/2026-12-29-runtime-comparison
case ${1:-buffers} in
    buffers)  before=split; after=buffers; stage=$d ;;
    streams)  before=buffers; after=streams; stage=$v/2026-12-30-cursor-words ;;
    builder)  before=streams; after=builder; stage=$v/2026-12-30-list-builders ;;
    *) exit 2 ;;
esac
w=$(bash "$stage/versions.sh" "$(mktemp -d)/work")
ln -s "$w/old" "$w/control"
echo "$w"
bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" "$before" "$after"
bash "$cross/prepare.sh" "$EXAMPLES" "$w/languages"
(cd "$w/languages" && sha256sum -c "$cross/inputs.sha256")
ulimit -s 65536
export YUAMI_CACHE=off YULANG_CACHE=off YUAMI_BENCH_CPU=2
cd "$w/current"
a=$w/$before-jit
b=$w/$after-jit
taskset -c 2 python3 -B "$cross/compare_jit.py" "$w/compared" msort fib tak --run "$w/languages" "$a/yuami" "$b/yuami"
taskset -c 6 python3 -B "$d/edges.py" "$w/edge" "$a/yuami" "$b/yuami"
for key in repeat reversed; do
    if [[ $key == reversed ]]; then a=$w/$after-jit; b=$w/$before-jit; fi
    taskset -c 2,4,16 python3 -B "$base/pairs.py" --blocks 64 "$EXAMPLES" "$a" "$b" fib msort tak >"$w/$key.csv"
    python3 -B "$base/pairs.py" --blocks 64 "$w/$key.csv"
done
mkdir "$w/inputs"
keys=(generate-4096 sort-4096 all-10000)
python3 -B "$v/2026-12-29-countdown-split/split.py" --inputs "$w/inputs" "${keys[@]}"
for name in "$before" "$after"; do
    lib=$w/$name-jit
    out=$w/count-$name
    cp -a "$w/inputs" "$out"
    taskset -c 17,18 bash "$v/2026-12-29-column-scans/ir.sh" "$lib" "$out" "${keys[@]}"
    grep -H '^summary:' "$out/"*.cg
    for key in all-10000 sort-4096; do
        bash "$d/active.sh" "$lib" "$w/$name-$key" "$out/$key.yu" 300
    done
done

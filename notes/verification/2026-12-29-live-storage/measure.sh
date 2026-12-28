# Compare complete public output before interpreting instruction counts and times.
set -euo pipefail
ulimit -s 65536
v=$(dirname "$(dirname "$(realpath "$0")")")
p="$v/2026-12-28-body-storage"
out=$(realpath "$2")
font=$(realpath "$3")
cd "$1"
export YUAMI_CACHE=off YULANG_CACHE=off YUMARK_FONTS="$(dirname "$font")"
unset MIMALLOC_PURGE_DELAY MIMALLOC_ALLOW_THP
meter="$out/meter.tsv"
for t in before hold phase; do
    for task in paths graphics; do
        src=examples/yumark_$task/main.yu
        /usr/bin/time -a -o "$meter" -f "$t-$task-count\t1\t%e\t%x" \
            timeout 120 nice -n10 taskset -c 12 "$out/$t-count" "$src" >"$out/$t-$task.alloc"
    done
done
for first in 0 1; do
    flags=()
    if [[ $first == 1 ]]; then flags+=(reverse); fi
    /usr/bin/time -a -o "$meter" -f "series-$first\t9\t%e\t%x" timeout 520 nice -n9 taskset -c 8 \
        python3 -B "$p/bench.py" "$out" phase "$font" "${flags[@]}" > "$out/times-$first.jsonl"
done
for t in before phase; do
    for task in paths graphics; do
        src=examples/yumark_$task/main.yu
        printf '0\n' | /usr/bin/time -a -o "$meter" -f "$t-$task-ir\t1\t%e\t%x" \
            timeout 240 nice -n11 taskset -c 12 valgrind --tool=callgrind --collect-atstart=no \
            --callgrind-out-file="$out/$t-$task.cg" "$out/$t-ir" "$src" "$out/actual" \
            2>"$out/$t-$task-ir.log" > /dev/null
        cmp "$out/actual" "$out/$task-compile-before.out"
    done
done

# Run at the checkout root with EXAMPLES pointing at the original sources.
set -euo pipefail
: "${EXAMPLES:?absolute path to the comparison directory}"
export EXAMPLES YUAMI_CACHE=off YULANG_CACHE=off
v=$PWD/notes/verification
d=$v/2026-12-29-induction-entry
cross=$v/2026-12-29-runtime-comparison
base=$v/2026-12-29-word-counts
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
ln -s "$w/old" "$w/control"
echo "$w"
ulimit -s 65536
for mode in jit plain; do
    if [[ $mode == jit ]]; then
        bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" clear guard
        suffix=jit
    else
        bash "$v/2026-12-29-column-scans/build.sh" "$w" clear guard
        suffix=rlib
    fi
    (
        cd "$w/current"
        a=$w/clear-$suffix
        b=$w/guard-$suffix
        taskset -c 8 python3 -B "$d/clock.py" "$w/$mode-inputs" "$a/yuami" "$b/yuami" > "$w/$mode.csv"
        python3 -B "$d/clock.py" "$w/$mode.csv"
        taskset -c 6-8 python3 -B "$base/pairs.py" "$EXAMPLES" "$a" "$b" state exit nondet fib tak > "$w/$mode-pairs.csv"
        python3 -B "$base/pairs.py" "$w/$mode-pairs.csv"
    )
done
mkdir "$w/compared"
bash "$cross/prepare.sh" "$EXAMPLES" "$w/languages"
taskset -c 8 python3 -B "$cross/compare_jit.py" "$w/compared" state --run "$w/languages" "$w/clear-jit/yuami" "$w/guard-jit/yuami"

# Add the two stdout fixtures to a workspace created by the VM comparison.
set -euo pipefail
ulimit -s 65536
base=$(realpath notes/verification)
p="$base/2026-12-28-body-storage"
e="$base/2026-12-29-curve-execution"
w=$(realpath "${1:?workspace}")
source_root="$w/before"
target="$w/target"
export YUAMI_CACHE=off YULANG_CACHE=off YUMARK_FONTS="$w/fonts"
source "$p/workers.sh"
cd "$source_root"
for v in before after; do
    opts=(--edition 2024 -C opt-level=3 "${deps[@]}" --extern "yu_core=$w/lib$v.rlib")
    dest="$h/$v"
    mkdir "$dest"
    rustc "${opts[@]}" "$e/decimal.rs" -o "$h/$v-decimal"
    python3 -B "$e/decimal_check.py" "$h/$v-decimal"
    rustc "${opts[@]}" "$h/run.rs" -o "$h/$v-run"
    rustc "${opts[@]}" "$h/run.rs" --cfg count -o "$h/$v-count"
    clock=(/usr/bin/time -a -o "$w/meter.tsv" -f)
    for t in polyline angles; do
        source_file="notes/verification/2026-12-27-render/$t.yu"
        if [[ $t == polyline ]]; then
            printf '0\n' | "${clock[@]}" "$v-polyline-callgrind\t%e\t%x" timeout 300 taskset -c 12 \
                valgrind --tool=callgrind --callgrind-out-file="$dest/polyline.cg" \
                "$h/$v-run" "$source_file" "$dest/polyline.txt"
        fi
        printf '0\n' | "${clock[@]}" "$v-$t-count\t%e\t%x" timeout 120 taskset -c 12 \
            "$h/$v-count" "$source_file" "$dest/$t.real" > "$dest/$t.stats"
    done
done
python3 -B "$e/profile.py" "$h/before" "$h/after" | tee "$w/curves.jsonl"
/usr/bin/time -a -o "$w/meter.tsv" -f 'repeats-curves\t%e\t%x' timeout 350 taskset -c 8 \
    python3 -B "$e/curves.py" "$h" after > "$w/curves.csv"
python3 -B "$e/curves.py" "$w/curves.csv"
/usr/bin/time -a -o "$w/meter.tsv" -f 'repeats-short\t%e\t%x' timeout 240 taskset -c 8 \
    python3 -B "$e/short.py" "$h" after > "$w/short.csv"
python3 -B "$e/short.py" "$w/short.csv"

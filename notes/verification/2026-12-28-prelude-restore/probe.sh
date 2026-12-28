# After compare.sh. Each reader gets the same roots, in the same order.
set -euo pipefail
e=$(realpath notes/verification/2026-12-28-prelude-restore)
w=$(realpath "${1:?workspace built with before and dense}")
export CARGO_NET_OFFLINE=true CARGO_TARGET_DIR="$w/probe-target"
unset MIMALLOC_ALLOW_THP MIMALLOC_PURGE_DELAY
python3 -B "$e/dense.py" "$w/before-images" "$w/recode"
diff -qr "$w/recode" "$w/dense-images"
mkdir "$w/probe"
python3 -B "$e/probe.py" "$w/before" "$w/probe"
cd "$w/probe"
test "$(wc -l < files.tsv)" = 231
bin="$CARGO_TARGET_DIR/release/restore_probe"
input=("$w/before/lib/std" "$w/before-images")
variants=(before slice room direct)
measure() {
    local stage=$1 timing=$2 v
    cargo build --offline --release
    "$bin" check "${input[@]}"
    if [[ $timing ]]; then
        /usr/bin/time -o "$w/meter.tsv" -a -f "$timing\t%e\t%x" timeout 160 taskset -c 8 \
            "$bin" time "${input[@]}" > "$w/$timing.csv"
    fi
    for v in "${variants[@]}"; do
        /usr/bin/time -o "$w/meter.tsv" -a -f "$stage-$v\t%e\t%x" timeout 160 nice -n 9 taskset -c 8 \
            valgrind --tool=callgrind --callgrind-out-file="$w/$stage-$v.cg" "$bin" "$v" "${input[@]}"
    done
}
measure restore ''
python3 -B "$e/add_dense.py" "$w/dense"
variants=(before slice dense direct)
input+=("$w/dense-images")
measure dense time
python3 -B "$e/scheduling.py"
measure cpu scheduled
python3 -B "$e/thread_cpu.py"
measure thread thread
python3 -B "$e/results.py" "$w"

# Run after the VM compare.sh. Each line requests a different lexical input.
set -euo pipefail
ulimit -s 65536
e=$(realpath notes/verification/2026-12-28-local-names)
p="$e/../2026-12-28-body-storage"
w=$(realpath "${1:?workspace with release libraries}")
shift
export YUAMI_CACHE=off YULANG_CACHE=off YUMARK_FONTS="$w/fonts"
unset MIMALLOC_ALLOW_THP MIMALLOC_PURGE_DELAY
python3 -B "$e/../2026-12-28-name-lookup/inputs.py" "$w"
python3 -B "$e/wide.py" "$w"
cd "$w/before"
for v in before "$@"; do
    tasks=(local7 prefix7 local8 prefix8 local64 prefix64 shadow flat)
    case "$v" in
        linear) tasks=(local7 local64 shadow flat) ;;
        labels) tasks=(shadow) ;;
        dense) tasks=(local7 prefix7 local64 flat shadow) ;;
    esac
    for task in "${tasks[@]}"; do
        out="$w/$task-$v"
        meter=(/usr/bin/time -a -o "$w/meter.tsv" -f)
        "${meter[@]}" "$task-$v-cg\t%e\t%x" timeout 185 nice -n 8 taskset -c 12 valgrind \
            --tool=callgrind --callgrind-out-file="$out.cg" "$w/$v-count" "$w/$task.yu" \
            > "$out.cg-alloc" 2>"$out.cg-log"
        "${meter[@]}" "$task-$v-alloc\t%e\t%x" timeout 100 nice -n 8 taskset -c 12 \
            "$w/$v-count" "$w/$task.yu" > "$out.alloc"
    done
    if [[ $v != before ]]; then
        python3 -B "$p/observe.py" "$w" "$v" "${tasks[@]}" >"$w/$v-controls.jsonl"
    fi
done

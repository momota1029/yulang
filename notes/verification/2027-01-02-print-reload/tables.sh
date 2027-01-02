#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
d=$(realpath "$1")
out=$(realpath "$2")
{
    echo 'version,variant,raw,steps,step_capacity,step_bytes,events,event_capacity,event_bytes,rows,row_capacity,row_bytes,instructions,code_capacity,instruction_bytes,entries,public,simple,other,nominal,calls,unusual,prefix'
    cat "$d/before.csv" "$d/cross.csv" "$d/after.csv"
} > "$out/sizes.csv"
{
    echo 'version,variant,total,snapshots,largest_slots,clauses,arm_steps,snapshot'
    for version in before after; do
        awk -v v="$version" 'BEGIN {OFS=","}
            /^scope / && $2 > size {size=$2; n=$3; steps=$4; snapshot=$5}
            /^handlers / {if(!size || snapshot!="false")exit 1;print v,i+0,$2,$3,size,n,steps,snapshot; i++; size=0}
            END {if(i!=6) exit 1}
        ' "$d/check-$version.log"
    done
} > "$out/handlers.csv"
python3 -B notes/verification/2027-01-02-bundled-print/records.py "$d" > "$out/records.csv"
python3 -B notes/verification/2027-01-02-print-initializers/decode.py "$d" before after > "$out/cpu.csv"
python3 -B "$here/counts.py" "$d" before after > "$out/counts.csv"

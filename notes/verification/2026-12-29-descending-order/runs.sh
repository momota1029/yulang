# Source this file after setting w to a workspace from versions.sh.
set -euo pipefail
v=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
cd "$w/current"
ulimit -s 65536
export YUAMI_CACHE=off YULANG_CACHE=off

trial_order() {
    local label=$1 source=$2 left=$3 right=$4
    shift 4
    taskset -c 6-8 nice -n9 python3 -B "$driver" "$w/$compiler-jit" \
        "$w/$source/lib/std/stats/order.yu" "$left:$right" "$@" > "$w/$label.csv"
    python3 -B "$driver" "$w/$label.csv"
}

public_order() {
    local left=$1 right=$2
    shift 2
    mkdir "$w/inputs" "$w/public"
    python3 -B "$driver" --inputs "$w/inputs" "$@"
    python3 -B "$v/2026-12-29-two-runs/boundaries.py" "$w/public"
    for mode in jit rlib; do
        for variant in "$left" "$right"; do
            bash "$v/2026-12-29-stable-order/counters.sh" "$w/$variant-$mode-counter" "$w/$variant-$mode" "$w/inputs/"*.yu
        done
        taskset -c 6-8 nice -n10 python3 -B "$driver" --measure "$w/$left-$mode" "$w/$right-$mode" "$@" > "$w/$mode.csv"
        python3 -B "$driver" "$w/$mode.csv"
        for f in "$w/public/"*.yu; do
            "$w/$right-$mode/yuami" run --depth 65536 "$f" > "$w/got"
            cmp "$w/got" "${f%.yu}.out"
        done
    done
}

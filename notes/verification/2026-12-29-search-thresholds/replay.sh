# Run from the repository root with EXAMPLES set to the supplied programs.
set -euo pipefail
: "${EXAMPLES:?path to comparison programs}"
export EXAMPLES YUAMI_CACHE=off YULANG_CACHE=off
v=$PWD/notes/verification
d=$v/2026-12-29-search-thresholds
base=$v/2026-12-29-word-counts
probe=$v/2026-12-29-prepend-frames/branch.py
ulimit -s 65536

yuami_search_times() {
    local w=$1 name=$2
    local a=$w/search-jit b=$w/$name-jit out=$w/$name-data
    local keys=(visit-{4,7,8,9,10,11,12,14,17} member-{4,8,12,14} queens-{4,6,7,8,9,10,11} {first,last,sum}-{8,256})
    mkdir -p "$out/inputs"
    cd "$w/current"
    python3 -B "$probe" --inputs "$out/inputs" "${keys[@]}"
    for dir in "$a" "$b";do
        bash "$base/link.sh" "$base/routes.rs" "$dir" "$dir-count"
        "$dir-count" counts "$out/inputs/"*.yu > "$dir-counts.txt"
    done
    cmp "$a-counts.txt" "$b-counts.txt"
    taskset -c 6-8 python3 -B "$probe" "$a" "$b" "${keys[@]}" > "$out/jit.csv"
    python3 -B "$probe" "$out/jit.csv"
    taskset -c 8 python3 -B "$base/compare.py" "$EXAMPLES" "$out/timed" "$a/yuami" "$b/yuami" queens nondet
    taskset -c 6-8 python3 -B "$base/pairs.py" "$EXAMPLES" "$a" "$b" queens nondet msort words tak fib collatz mandel trees > "$out/jit-pairs.csv"
    python3 -B "$base/pairs.py" "$out/jit-pairs.csv"
    taskset -c 6-8 python3 -B "$d/starts.py" 16 "$a" "$b" warm visit-{8,9,10,11,14} queens-{6,7,8,9,10,11} > "$out/warm.csv"
    python3 -B "$d/starts.py" 16 "$out/warm.csv"
    taskset -c 6-8 python3 -B "$d/starts.py" 4 "$a" "$b" all,warm queens-12 > "$out/large.csv"
    python3 -B "$d/starts.py" 4 "$out/large.csv"
}

yuami_search_trials() {
    local w=$1
    cd "$w/current"
    mkdir "$w/queries"
    python3 -B "$probe" --inputs "$w/queries" queens-{10,11,12}
    for n in 10 11 12; do
        steps=(1 2 4 8 0)
        if [[ $n == 12 ]]; then steps=(3 4 5 6 7 8); fi
        for step in "${steps[@]}";do
            prefix=$w/queries/queens-$n
            taskset -c 8 env YU_JIT=b YU_EVENTS=1 YU_STRIDE="$step" YU_WARM=512 "$w/tune-jit/yuami" run --depth 65536 "$prefix.yu" >"$prefix-$step.out" 2>"$prefix-$step.txt"
            cmp "$prefix.out" "$prefix-$step.out"
        done
    done
    yuami_run_trial() {
        local label=$1
        shift
        taskset -c 6-8 python3 -B "$d/trial.py" "$w/tune-jit" "$@" > "$w/$label.csv"
        python3 -B "$d/trial.py" "$w/$label.csv"
    }
    yuami_run_trial generator b.512.1,s.512.1,n.512.1,ns.512.1 10 visit-{9,10,14} queens-{7,8,9,10} warm-visit-{9,14} warm-queens-{8,10}
    yuami_run_trial stride b.512.1,b.512.2,b.512.4,b.512.8,b.512.0 8 queens-{8,9,10,11} visit-17 warm-queens-{10,11}
    yuami_run_trial threshold b.128.4,b.320.4,b.512.4,b.1024.4,b.1152.4,b.2048.4,b.100000000.4 16 visit-{7,8,9,10,11,12} queens-{4,6,7,8} warm-visit-{8,9,10} warm-queens-{6,7,8}
    yuami_run_trial larger b.512.3,b.512.4,b.512.5,b.512.6,b.512.7,b.512.8 6 queens-{10,11,12} warm-queens-{10,11,12}
}

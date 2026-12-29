# From the checkout root, with the original comparison directory in EXAMPLES.
# Each stage reconstructs its own isolated source pair.
set -euo pipefail
: "${EXAMPLES:?absolute path to comparison directory}"
export EXAMPLES
v=$PWD/notes/verification
common=$v/2026-12-29-scalar-transfer
base=$v/2026-12-29-word-counts
ir=$v/2026-12-29-column-scans
cross=$v/2026-12-29-runtime-comparison
stage=${1:?verification directory}
d=$v/$stage
driver=$common/responses.py
keys=(state-{1,8,256,4096,100000} {read,swap}-{256,4096,100000} plain-{256,4096,32768} {stack,wide}-{256,4096} {outer,fork}-{2,10})
counters=({state,read,swap,stack}-4096)
controls=(state exit nondet fib tak collatz mandel)
case $stage in
    2026-12-29-scalar-transfer)
        before=ordinary
        after=scalar
        ;;
    2026-12-29-state-induction)
        before=scalar
        after=step
        driver=$d/advance.py
        keys=(state-{0,1,8,256,4096,100000} {up,down,ticks}-{7,2000,200000} early-50000 "${keys[@]:5}")
        counters+=({up,down,ticks}-2000)
        ;;
    2026-12-29-guarded-lookup|2026-12-29-visible-guards)
        before=step
        after=column
        if [[ $stage == 2026-12-29-visible-guards ]]; then
            before=column
            after=clear
        fi
        keys=(outer-{1,2,6,8,10,12} fork-{2,8,10} {state,read,swap}-{256,100000} {stack,wide}-{256,4096})
        counters=(outer-{6,8,10,12} fork-10 stack-4096)
        controls=(state exit nondet tak fib)
        ;;
    *) exit 2 ;;
esac

w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
ln -s "$w/old" "$w/control"
echo "$w"
ulimit -s 65536
export YUAMI_CACHE=off YULANG_CACHE=off
mkdir "$w/inputs"
python3 -B "$driver" --inputs "$w/inputs" "${keys[@]}"
for mode in jit plain; do
    if [[ $mode == jit ]]; then
        bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" "$before" "$after"
        suffix=jit
    else
        bash "$ir/build.sh" "$w" "$before" "$after"
        suffix=rlib
    fi
    (
        cd "$w/current"
        a=$w/$before-$suffix
        b=$w/$after-$suffix
        for version in before after; do
            bin=$a
            if [[ $version == after ]]; then bin=$b; fi
            dest=$w/$mode-$version
            bash "$base/link.sh" "$base/routes.rs" "$bin" "$dest-counter"
            "$dest-counter" counts "$w/inputs/"*.yu > "$dest.txt"
        done
        cmp "$w/$mode-before.txt" "$w/$mode-after.txt"
        taskset -c 6-8 python3 -B "$driver" "$a" "$b" "${keys[@]}" > "$w/$mode.csv"
        python3 -B "$driver" "$w/$mode.csv"
        if [[ $after == scalar || $after == step ]]; then
            taskset -c 8 python3 -B "$base/compare.py" "$EXAMPLES" "$w/$mode-checks" "$a/yuami" "$b/yuami" state
        fi
        taskset -c 6-8 python3 -B "$base/pairs.py" "$EXAMPLES" "$a" "$b" "${controls[@]}" > "$w/$mode-pairs.csv"
        python3 -B "$base/pairs.py" "$w/$mode-pairs.csv"
        if [[ $mode == plain ]]; then
            for version in before after; do
                bin=$a
                if [[ $version == after ]]; then bin=$b; fi
                dest=$w/$version
                mkdir "$dest"
                python3 -B "$driver" --inputs "$dest" "${counters[@]}"
                taskset -c 17,18 bash "$ir/ir.sh" "$bin" "$dest" "${counters[@]}"
                grep '^summary: ' "$dest/"*.cg
            done
        fi
    )
done
if [[ $after == step ]]; then
    mkdir "$w/compared"
    bash "$cross/prepare.sh" "$EXAMPLES" "$w/languages"
    taskset -c 8 python3 -B "$cross/compare_jit.py" "$w/compared" state --run "$w/languages" "$w/$before-jit/yuami" "$w/$after-jit/yuami"
fi

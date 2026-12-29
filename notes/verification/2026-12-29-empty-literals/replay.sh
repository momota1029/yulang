# From the checkout root, with the original comparison directory in EXAMPLES.
# Each stage reconstructs its own isolated source pair.
set -euo pipefail
: "${EXAMPLES:?absolute path to comparison directory}"
export EXAMPLES
v=$PWD/notes/verification
base=$v/2026-12-29-word-counts
ir=$v/2026-12-29-column-scans
stage=$1
d=$v/$stage
controls=(msort queens nondet trees fib tak sieve state strings words)
case $stage in
    2026-12-29-empty-literals)
        before=search
        after=empty
        driver=$d/empty.py
        keys=({empty,one,boxes,arithmetic,identity}-{16,1024,32768} {generate,split,merge,sort,all}-{256,4096} all-10000)
        counters=({empty,one,boxes,arithmetic,identity,merge,sort}-4096)
        controls=(exit queens state msort trees nondet words fib)
        ;;
    2026-12-29-list-cursors)
        before=empty
        after=cursors
        driver=$d/cursors.py
        keys=({merge,common,all}-{2,16,256,4096,10000} {emptying,descending,generate,split,sort}-4096)
        counters=({merge,common,emptying,descending,split,sort}-4096)
        ;;
    2026-12-29-countdown-split)
        before=cursors
        after=split
        driver=$d/split.py
        keys=({split,half,all}-{2,16,256,4096,10000} {short,swapped,full,long,seeded,generate,merge,sort}-4096)
        counters=({split,half,swapped,seeded,sort,all}-4096)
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
        if [[ $after != empty ]]; then
            python3 -B "$d/edges.py" "$w/check-$mode"
            for f in "$w/check-$mode/"*.yu; do
                "$b/yuami" run --depth 65536 "$f" > "$f.got"
                cmp "$f.got" "${f%.yu}.out"
            done
            taskset -c 8 python3 -B "$base/compare.py" "$EXAMPLES" "$w/$mode-checks" "$a/yuami" "$b/yuami" msort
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

if [[ $after == empty ]]; then
    cd "$w/current"
    for key in repeat reversed; do
        a=$w/$before-rlib
        b=$w/$after-rlib
        if [[ $key == reversed ]]; then
            a=$w/$after-rlib
            b=$w/$before-rlib
        fi
        taskset -c 6-8 python3 -B "$driver" --blocks 64 "$a" "$b" {arithmetic,empty,boxes,identity}-{4096,32768,131072} > "$w/$key.csv"
        python3 -B "$driver" --blocks 64 "$w/$key.csv"
    done
fi

# Run from the worktree root. EXAMPLES must point to the original files.
set -euo pipefail
: "${EXAMPLES:?absolute comparison inputs}"
v=$PWD/notes/verification
cross=$v/2026-12-29-runtime-comparison
d=$v/2026-12-30-lists-and-powers
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
ln -s "$w/old" "$w/control"
echo "$w"
bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" terms blend together
bash "$cross/prepare.sh" "$EXAMPLES" "$w/languages"
(cd "$w/languages" && sha256sum -c "$cross/inputs.sha256")
ulimit -s 65536
export YUAMI_CACHE=off YULANG_CACHE=off YUAMI_BENCH_CPU=2
cd "$w/current"
for tag in blend together; do
    taskset -c 2 python3 -B "$cross/compare_jit.py" "$w/compare-$tag" msort fib tak words --run "$w/languages" "$w/terms-jit/yuami" "$w/$tag-jit/yuami"
done
a=$w/terms-jit
b=$w/together-jit
for key in repeat reversed; do
    if [[ $key == reversed ]]; then a=$w/together-jit; b=$w/terms-jit; fi
    run=$v/2026-12-29-word-counts/pairs.py
    taskset -c 2,4,16 python3 -B "$run" --blocks 64 "$EXAMPLES" "$a" "$b" fib msort tak >"$w/$key.csv"
    python3 -B "$run" --blocks 64 "$w/$key.csv"
done
for label in terms blend together; do
    dir=$w/ir-$label
    mkdir "$dir"
    sed -n '2p' "$EXAMPLES/yu/fib.yu" >"$dir/fib27.yu"
    printf 'say 0\nmy z = fib 27\nsay 1\nsay z\n' >>"$dir/fib27.yu"
    printf '0\n1\n196418\n' >"$dir/fib27.out"
    bash "$v/2026-12-29-column-scans/ir.sh" "$w/$label-jit" "$dir" fib27
    grep '^summary:' "$dir/fib27.cg"
done

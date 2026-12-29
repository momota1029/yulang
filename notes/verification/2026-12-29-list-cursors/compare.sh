# Use the work directory reported by empty-literals/replay.sh.
set -euo pipefail
: "${EXAMPLES:?directory with b.c and yu/}"
v=$PWD/notes/verification
d=$v/2026-12-29-runtime-comparison
base=$v/2026-12-29-word-counts
ir=$v/2026-12-29-column-scans
w=${1:?work directory}
after=${2:?cursors or split}
case $after in
    cursors) ;;
    split) bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" empty ;;
    *) exit 2 ;;
esac
bash "$d/prepare.sh" "$EXAMPLES" "$w/languages"
(cd "$w/languages" && sha256sum -c "$d/inputs.sha256")
cd "$w/current"
ulimit -s 65536
export YUAMI_CACHE=off YULANG_CACHE=off
taskset -c 8 python3 -B "$d/compare_jit.py" "$w/compared" msort fib tak --run "$w/languages" "$w/empty-jit/yuami" "$w/$after-jit/yuami"
if [[ $after == split ]]; then exit 0; fi
for key in repeat reversed; do
    a=$w/empty-jit
    b=$w/cursors-jit
    if [[ $key == reversed ]]; then a=$w/cursors-jit; b=$w/empty-jit; fi
    taskset -c 6-8 python3 -B "$base/pairs.py" --blocks 64 "$EXAMPLES" "$a" "$b" fib msort tak >"$w/$key.csv"
    python3 -B "$base/pairs.py" --blocks 64 "$w/$key.csv"
done
cd - >/dev/null
t=$(bash "$v/2026-12-30-integer-powers/versions.sh" "$(mktemp -d)/work")
ln -s "$t/old" "$t/control"
bash "$v/2026-12-29-native-indexed-loops/build.sh" "$t" power
cd "$w/current"
for version in empty cursors power; do
    dest=$w/ir-$version
    mkdir "$dest"
    bin=$w/$version-jit
    if [[ $version == power ]]; then bin=$t/power-jit; fi
    sed -n '2p' "$EXAMPLES/yu/fib.yu" >"$dest/fib27.yu"
    printf 'say 0\nmy z = fib 27\nsay 1\nsay z\n' >>"$dest/fib27.yu"
    printf '0\n1\n196418\n' >"$dest/fib27.out"
    taskset -c 17,18 bash "$ir/ir.sh" "$bin" "$dest" fib27
    grep '^summary: ' "$dest/fib27.cg"
done

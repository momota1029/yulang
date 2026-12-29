# Run at the checkout root. EXAMPLES points to the original Yuami programs.
set -euo pipefail
v=$PWD/notes/verification
d=$v/${1:?comparison directory name}
root=$v/2026-12-30-integer-powers
inputs=$v/2026-12-30-reuse-integers
link=$v/2026-12-29-word-counts/link.sh
sizes=(130 512 1024 2048 4096 16000 60000)
passes=3
peer=$root
shift_flags=()
peer_flags=()
case $1 in
    2026-12-30-integer-powers) a=reuse135; b=power; proof=Shift ;;
    2026-12-30-two-squares) a=power; b=squares; proof=Quadratic ;;
    2026-12-30-quadratic-prefix)
        a=squares; b=prefix; proof=Prefix
        sizes=(130 188 256 512 1010 1024 2048 4096 16000 60000)
        passes=9 ;;
    *) exit 2 ;;
esac
if [[ $b != power ]]; then
    peer=$v/2026-12-30-two-squares
    peer_flags=(--peers "$peer")
    shift_flags=(--short)
fi
(cd lean && lake env lean --trust=0 -DwarningAsError=true "$d/$proof.lean")
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
printf '%s\n' "$w"
ln -s "$w/old" "$w/control"
bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" "$a" "$b"
python3 -B "$inputs/inputs.py" "$w/inputs"
bash "$peer/build.sh" "$w/$a-jit" "$w/double"
cd "$w/current"
ulimit -s 65536
export EXAMPLES YUAMI_CACHE=off YULANG_CACHE=off
for name in "$a" "$b"; do
    bash "$link" "$inputs/count.rs" "$w/$name-jit" "$w/$name-count"
    "$w/$name-count" "$w/inputs/"*.yu
done
bash "$link" "$v/2026-12-30-wide-rows/check.rs" "$w/$b-jit" "$w/check"
valgrind --leak-check=full --smc-check=all-non-file --errors-for-leak-kinds=definite,indirect --error-exitcode=61 "$w/check" "$w/inputs/"*.yu
taskset -c 8 python3 -B "$root/compare.py" double "$w/double" "$w/$b-jit/yuami" "${sizes[@]}" --passes "$passes" "${peer_flags[@]}"
taskset -c 8 python3 -B "$root/compare.py" shifts "$w/shifts" "$w/$b-jit/yuami" "${sizes[@]}" --passes "$passes" --rolling "$w/$a-jit/yuami" "${shift_flags[@]}"

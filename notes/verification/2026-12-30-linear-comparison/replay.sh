# From the repository root. Select fresh inputs or an equal-sized per-batch table.
set -euo pipefail
v=$PWD/notes/verification
driver=$v/2026-12-30-linear-comparison
lookup=$v/2026-12-30-lookup-comparison
d=$v/2026-12-30-integer-inputs
case ${1:-fresh} in
    fresh) sources=$driver ;;
    lookup) sources=$lookup ;;
    *) exit 2 ;;
esac
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
ln -s "$w/old" "$w/control"
bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" layer wider fold branch input
export YUAMI_CACHE=off YULANG_CACHE=off
export OCAMLOPT=${OCAMLOPT:-$(opam var bin --switch=default)/ocamlopt}
export EXAMPLES
ulimit -s 65536
cd "$w/current"
measure_columns() {
    local dest=$w/$1
    shift
    bash "$driver/build.sh" "$dest" "$sources"
    taskset -c 8 python3 -B "$driver/compare.py" --sources "$sources" "$dest" "$@"
}
if [[ $sources == "$driver" ]]; then
    measure_columns source Yuami="$w/layer-jit/yuami"
    measure_columns columns prior="$w/wider-jit/yuami" rows="$w/fold-jit/yuami"
    measure_columns both rows="$w/fold-jit/yuami" tail="$w/branch-jit/yuami"
    bash "$v/2026-12-29-word-counts/link.sh" "$driver/profile.rs" "$w/layer-jit" "$w/profile"
    for kind in tree loop; do
        taskset -c 15 perf record -q -m 128 -e cpu-clock:u -F 2201 -o "$w/$kind.data" -- "$w/profile" 300 "$driver/cases/$kind.yu"
        perf report --no-children --stdio -i "$w/$kind.data" --sort symbol --percent-limit 0.45 --no-call-graph
    done
else
    measure_columns rows Yuami="$w/fold-jit/yuami"
    measure_columns both Yuami="$w/branch-jit/yuami"
fi
measure_columns inputs tail="$w/branch-jit/yuami" direct="$w/input-jit/yuami"
printf '%s\n' "$w"

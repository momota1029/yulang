# Use the Python interpreter with NumPy and SciPy in PYTHON.
set -euo pipefail
v=$PWD/notes/verification
driver=$v/2026-12-30-quantile-comparison
w=$(bash "$v/2026-12-30-selected-levels/versions.sh" "$(mktemp -d)/work")
ln -s "$w/old" "$w/control"
bash "$v/2026-12-29-column-scans/build.sh" "$w" picks
bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" picks common step joint cut groups
cd "$w/current"
ulimit -s 65536
python=${PYTHON:-python3}
measure_quantiles() {
    local dest=$w/measurement-$1
    local first=$w/$2-jit/yuami
    local second=$w/$3-jit/yuami
    shift 3
    taskset -c 8 "$python" -B "$driver/versus.py" "$@" "$dest" before="$first" after="$second"
}
taskset -c 8 "$python" -B "$driver/versus.py" "$w/leading" plain="$w/picks-rlib/yuami" jit="$w/picks-jit/yuami"
measure_quantiles repeated picks common
measure_quantiles wide common step
measure_quantiles cut joint cut
measure_quantiles fast picks cut
measure_quantiles expanded cut groups --expanded
printf '%s\n' "$w"

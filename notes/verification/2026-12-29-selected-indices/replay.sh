# Replay a prepared-column comparison. Run from the repository root.
set -euo pipefail
d=$(realpath "${1:?directory with versions.sh}")
py=$(realpath "${2:?input generator}")
a=$3
b=$4
shift 4
cases=("$@")
v=$PWD/notes/verification
p=$v/2026-12-29-column-scans
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
printf 'workspace %s\n' "$w"
bash "$p/build.sh" "$w" "$a" "$b"
cd "$w/joint"
ulimit -s 65536
export YUAMI_CACHE=off YULANG_CACHE=off OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
mkdir "$w/check"
python3 -B "$py" --inputs "$w/check" 512 "${cases[@]}"
bash "$(dirname "$py")/full.sh" "$(dirname "$py")" "$w/$a-rlib/yuami" "$w/$b-rlib/yuami"
for t in "$a" "$b"; do
    bash "$v/2026-12-29-loop-references/observe.sh" "$w/$t-count" "$w/$t-rlib" "$w/check/"*.yu > "$w/$t-observe.txt"
done
taskset -c 6-8 nice -n9 python3 -B "$py" 128 "$w/$a-rlib" "$w/$b-rlib" "${cases[@]}" > "$w/$b.csv"
python3 -B "$py" 128 "$w/$b.csv"
for t in "$a" "$b"; do
    mkdir "$w/$t-ir"
    python3 -B "$py" --inputs "$w/$t-ir" 200000 "${cases[@]}"
    bash "$p/ir.sh" "$w/$t-rlib" "$w/$t-ir" "${cases[@]}"
done
python3 -B "$v/2026-12-29-offset-reads/counts.py" "$w/$a-ir" "$w/$b-ir"

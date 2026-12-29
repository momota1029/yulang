# Arguments are the staging directory, version optional edit probe, rounds per edit, rounds per engine and CPU.
set -euo pipefail
ulimit -s 65536
export SOURCE_DATE_EPOCH=1800000000
unset YUAMI_CACHE YULANG_CACHE
w=$1
tag=$2
v=$PWD/notes/verification
m=$v/2026-12-30-typesetting-costs
d=$v/2026-12-30-print-images
cli=$w/$tag-plain/yuami
probe=$d/edit.py
if [[ $# -gt 2 ]]; then probe=$3; fi
export XDG_CACHE_HOME="$w/storage"
mkdir -m700 "$XDG_CACHE_HOME"
taskset -c "${6:-4}" python3 -B "$m/pages.py" "$w/candidate" --rounds "${5:-12}" \
    --engine Yuami "$cli" >"$w/candidate.csv"
python3 -B "$m/pages.py" "$w/candidate.csv"
taskset -c 2 python3 -B "$probe" "$w/changes" "$cli" "${4:-10}" >"$w/changes.csv"
python3 -B "$m/pages.py" "$w/changes.csv"
for k in short paper; do
    cd "$w/candidate/$k"
    export XDG_CACHE_HOME=$w/private-$k
    mkdir -m700 "$XDG_CACHE_HOME"
    taskset -c 16 "$cli" article.yu -o "$w/$k-new.pdf"
    cmp "$w/$k-new.pdf" Yuami-default.pdf
    file=$(find "$XDG_CACHE_HOME" -name '*.yuc' -print -quit)
    before=$(stat -c %y "$file")
    taskset -c 16 valgrind --tool=callgrind --callgrind-out-file="$w/$k.cg" \
        "$cli" article.yu -o "$w/$k-reused.pdf"
    test "$before" = "$(stat -c %y "$file")"
    cmp "$w/$k-reused.pdf" Yuami-default.pdf
    awk -v name="$k-hot" '/^summary:/ {printf "%s\t%s\n",name,$2}' "$w/$k.cg" | tee -a "$w/ir.tsv"
done

set -euo pipefail
: "${YUMARK_FONTS:?absolute directory with the three Yumark fonts}"
d=$PWD/notes/verification/2026-12-30-typesetting-costs
w=$(mktemp -d)
echo "$w"
mkdir "$w/input"
git archive 1bb8792f68e00d509c035357e284f9ea52e77416 | tar -xf - -C "$w/input"
cp -a "$w/input" "$w/timed"
python3 -B "$d/instrument.py" "$w/timed"
bash "$d/build.sh" "$w" input timed
export SOURCE_DATE_EPOCH=1800000000 XDG_CACHE_HOME="$w/cache"
mkdir -m 700 "$XDG_CACHE_HOME"
ulimit -s 65536
taskset -c 4 python3 -B "$d/pages.py" "$w/pages" --engine Yuami "$w/input-plain/yuami" >"$w/results.csv"
python3 -B "$d/pages.py" "$w/results.csv"
for cpu in 4 2;do
    taskset -c "$cpu" python3 -B "$d/stages.py" "$w/pages" "$w/timed-plain/yuami" 8 >"$w/stages-$cpu.csv"
    python3 -B "$d/stages.py" "$w/stages-$cpu.csv"
done
bash "$d/build-reuse.sh" "$w/input" "$w/input-plain" "$w"
export YUAMI_CACHE=off YULANG_CACHE=off
for name in short paper math long; do
    (
        cd "$w/pages/$name"
        taskset -c 4 "$w/use-script" 14 2>"$w/$name-reuse.txt"
        for i in {0..13}; do cmp "reuse-$i.pdf" Yuami-default.pdf; done
    )
done

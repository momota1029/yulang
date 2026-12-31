#!/usr/bin/env bash
# Pass the prepared input root, one logical CPU, and a fresh output directory.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
root=$(realpath "$1")
cpu=$2
mkdir "$3"
out=$(realpath "$3")
d=$(mktemp -d "$out/work.XXXXXXXX")
trap 'rm -r -- "$d"' EXIT
trap 'exit 1' HUP INT TERM
cd "$d"
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off LINES="$here/lines.rs"
ulimit -c 0
sed 's|"$here/cold.rs"|"$LINES"|' "$here/../../2026-12-31-first-traversal/cold-link.sh" >link.sh
bash link.sh "${4:-$root/target/release}" ./lines
printf 'say: 1\n' >tiny.yu
echo 1 >tiny.out
cp "$root"/cases/{init,shared,offset,resume}.{yu,out} .
for case in tiny init shared offset resume; do
    timeout 120 taskset -c "$cpu" valgrind --quiet --tool=callgrind --dump-instr=yes \
        --compress-pos=no --compress-strings=no '--toggle-collect=*run_with_args*' \
        --callgrind-out-file="$case.ir" ./lines trace "$case.yu" >image.txt
done
for selection in all entry; do
    dest=$out/$selection
    mkdir "$dest"
    python3 -B "$here/select_lines.py" "$selection" >"$dest/sizes.txt"
    index=0
    for mode in main new new main; do
        /usr/bin/time -a -o "$dest/meter.tsv" -f "$mode\t$index\t%e\t%x" timeout 12 taskset -c "$cpu" \
            ./lines "$mode" tiny.yu init.yu shared.yu offset.yu resume.yu >"$dest/$mode-$index.csv"
        index=$((index+1))
    done
    (cd "$dest" && python3 -B "$here/summarize.py") >"$dest/report.txt"
done

#!/usr/bin/env bash
# Isolate traversal from construction, keeping one lookup/update per word.
set -euo pipefail
d=$1
exe=$2
export YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
python3 -B - "$d" <<'PY'
from pathlib import Path
import sys

d = Path(sys.argv[1])
lines = (d / "words/mixed-4096.yu").read_text().splitlines()
assert lines[6].startswith('my text = "')
build = lines[5].split(".fold 0")[0]
for name, expr in (("all", lines[5]), ("size", build.replace("= (", "= std::data::map::size ("))):
    src = "\n".join([*lines[1:5], expr, lines[6], "say: f text", ""])
    (d / (name + ".yu")).write_text(src)
PY
printf 'last_step\tIr\tanswer\n' >"$d/distinct.tsv"
for tag in all size; do
    file="$d/$tag"
    valgrind --quiet --tool=callgrind --callgrind-out-file="$file.cg" \
        "$exe" "$file.yu" >"$file.out"
    callgrind_annotate --auto=no --inclusive=yes --tree=calling --threshold=99 \
        "$file.cg" >"$file.ir"
    n=$(awk '/ \* .*:count::measured/ {gsub(",","",$1); print $1}' "$file.ir")
    [[ $n =~ ^[0-9]+$ ]]
    printf '%s\t%s\t%s\n' "$tag" "$n" "$(cat "$file.out")" >>"$d/distinct.tsv"
done
[[ $(cat "$d/size.out") == 4096 ]]
[[ $(cat "$d/all.out") == "$(awk -F, '$1=="mixed-4096" { print $5; exit }' "$d/words.csv")" ]]

# cwd holds article.yu and a reference PDF, third argument is the label.
set -euo pipefail
cli=$1
dir=$2
label=$3
export SOURCE_DATE_EPOCH=1800000000 YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
valgrind --tool=callgrind --callgrind-out-file="$dir/$label.cg" \
    "$cli" article.yu -o "$dir/$label.pdf" >"$dir/$label.out" 2>"$dir/$label.log"
cmp "$dir/$label.pdf" Yuami-default.pdf
awk -v id="$label" '/^summary: / {printf "%s\t%s\n",id,$2}' "$dir/$label.cg"

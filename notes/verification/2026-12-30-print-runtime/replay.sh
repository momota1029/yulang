set -euo pipefail
: "${YUMARK_FONTS:?absolute font directory}"
ulimit -s 65536
v=$PWD/notes/verification
m=$v/2026-12-30-typesetting-costs
d=$v/2026-12-30-print-runtime
w=$(bash "$v/2026-12-30-print-languages/versions.sh" "$(mktemp -d)/work")
echo "$w"
previous=$(bash "$v/2026-12-30-print-link/versions.sh" "$w/previous")
bash "$m/build.sh" "$previous" linear
export SOURCE_DATE_EPOCH=1800000000 XDG_CACHE_HOME="$w/private"
mkdir -m700 "$XDG_CACHE_HOME"
unset YUAMI_CACHE YULANG_CACHE
cli=$previous/linear-plain/yuami
taskset -c 2 python3 -B "$m/pages.py" "$w/pages" --pair --rounds 0 \
    --engine Yuami "$cli" >"$w/pages.csv"
for k in long math; do
    (cd "$w/pages/$k"
     export XDG_CACHE_HOME=$w/cache-$k
     mkdir -m700 "$XDG_CACHE_HOME"
     "$cli" article.yu -o initial.pdf
     cmp initial.pdf Yuami-default.pdf
     file=$(find "$XDG_CACHE_HOME" -name '*.yuc' -print -quit)
     before=$(stat -c %y "$file")
     taskset -c 16 valgrind --tool=callgrind --callgrind-out-file="$w/$k-hot.cg" \
        "$cli" article.yu -o reviewed.pdf
     cmp reviewed.pdf initial.pdf
     test "$before" = "$(stat -c %y "$file")"
     callgrind_annotate --auto=no --inclusive=yes --threshold=98 "$w/$k-hot.cg" >"$w/$k-hot-yes.txt")
done
cp -a "$w/full" "$w/counters"
python3 -B "$d/reads.py" "$w/counters"
export YUAMI_CACHE=off YULANG_CACHE=off CARGO_TARGET_DIR=$w/target
(cd "$w/counters"
 cargo build --offline --locked -j1 --config profile.dev.debug=0 --config profile.dev.incremental=false \
    -p yu-core --features syntax,pdf --bin yuami)
for k in long paper math short; do
    (cd "$w/pages/$k"
     taskset -c 12 "$w/target/debug/yuami" article.yu -o observed.pdf 2>"$w/$k-reads.log"
     cmp observed.pdf Yuami-default.pdf
     grep '^reads' "$w/$k-reads.log" |LC_ALL=C sort -k10,10nr -k6,6nr -k2,2n >"$w/$k-reads.tsv")
done

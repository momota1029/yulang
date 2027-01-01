set -euo pipefail
bin=$(realpath "$1")
input=$(realpath "$2")
dest=$(realpath "$3")
cd "$input"
ulimit -s 65536
unset YUAMI_CACHE YULANG_CACHE YUMARK_FONTS YUMARK_BODY_FONTS
export XDG_CACHE_HOME="$dest/checkpoints" SOURCE_DATE_EPOCH=1800000000
for kind in cold same trace; do
    if test "$kind" = trace; then export TRACE_BODIES=1 YUAMI_CACHE=off; fi
    taskset -c 2 "$bin" article.yu -o "$dest/$kind-diag.pdf" 2>"$dest/$kind.err"
    cmp "$dest/$kind-diag.pdf" "$dest/cold.pdf"
    grep -E '^(count |stage_ns|scope_ns)' "$dest/$kind.err"
done

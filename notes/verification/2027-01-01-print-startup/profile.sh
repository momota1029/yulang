set -euo pipefail
bin=$(realpath "$1")
folder=$(realpath "$2")
out=$(realpath "$3")
ulimit -s 65536
ulimit -c 0
unset YUAMI_CACHE YULANG_CACHE YUMARK_FONTS YUMARK_BODY_FONTS
export SOURCE_DATE_EPOCH=1800000000 XDG_CACHE_HOME="$out/profile-cache"
cd "$folder"
for mode in cold same; do
    /usr/bin/time -o "$out/$mode.time" -f '%e %U %S %M' perf record --no-buildid-cache -q -o "$out/$mode.data" -e cpu-clock:u -m 128 -F 2503 -- taskset -c 2 "$bin" article.yu -o "$out/$mode.pdf"
    cat "$out/$mode.time"
    find "$XDG_CACHE_HOME" -name '*.yuc' -printf '%s %T@\n'
    perf report --stdio -i "$out/$mode.data" --sort comm,symbol --percent-limit 0.4 >"$out/$mode.report"
    perf report --stdio -i "$out/$mode.data" --no-children --sort comm --percent-limit 0.1
done
cmp "$out/cold.pdf" "$out/same.pdf"
sha256sum "$out/cold.pdf"

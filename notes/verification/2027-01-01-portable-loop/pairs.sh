#!/usr/bin/env bash
# Each comparison starts two fresh, pinned processes per session.
set -euo pipefail
export YUAMI_CACHE=off YULANG_CACHE=off LC_ALL=C
here=$(realpath "$(dirname "$0")")
d=$(realpath "$1")
out=$(realpath "$2")
cpu=$3
pair=$(mktemp -d "$d/pair.XXXXXXXX")
trap 'rm -r -- "$pair"' EXIT
ln -s "$d/streams" "$pair/streams"
compare() {
    local name=$1
    ln -s "$d/$2" "$pair/run-base"
    ln -s "$d/$3" "$pair/run-jit"
    /usr/bin/time -a -o "$out/meter.tsv" -f "$name\t%e\t%x" timeout 120 taskset -c "$cpu" \
        python3 -B "$here/streams.py" measure "$pair" >"$out/$name.csv"
    python3 -B "$here/streams.py" report "$out/$name.csv" >"$out/$name.txt"
    unlink "$pair/run-base"
    unlink "$pair/run-jit"
}
case "$4" in
    controls)
        compare plain plain/run-base plain/run-jit
        compare with-jit run-base run-jit
        compare past-base plain/run-past plain/run-base
        compare past-new plain/run-past plain/run-jit
        ;;
    layout)
        for pad in 192 576 1024; do
            compare "base-$pad" plain/base-64 "plain/base-$pad"
            compare "new-$pad" plain/jit-64 "plain/jit-$pad"
        done
        for pad in 1024 576 192 64; do
            compare "versions-$pad" "plain/base-$pad" "plain/jit-$pad"
        done
        ;;
    second)
        compare with-jit run-base run-jit
        compare plain plain/run-base plain/run-jit
        ;;
    *) exit 2 ;;
esac

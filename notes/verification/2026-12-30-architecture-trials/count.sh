#!/usr/bin/env bash
# Run from repository root, after generating the region and word inputs.
set -euo pipefail
ulimit -s 65536
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
here=$(dirname "$0")
mkdir "$1"
d=$(realpath "$1")
cpu=$2
region=$3
words=$4
shift 4
printf 'case\tengine\tinstructions\tanswer\n'
for version in "$@"; do
    name=${version%%=*}
    lib=${version#*=}
    bash notes/verification/2026-12-29-word-counts/link.sh "$here/count.rs" "$lib" "$d/$name"
    for k in bfs long absent rect mixed-12 mixed-4096; do
        case "$name/$k" in counts/[!m]*|slice/mixed-*) continue ;; esac
        src=$region/$k.yu
        if [[ $k == mixed-* ]]; then src=$words/$k.yu; fi
        sed -e '/^my a0 = clock::now()/d' -e '/^my b0 = clock::now()/,$d' "$src" >"$d/$k.yu"
        out=$d/$name-$k
        taskset -c "$cpu" valgrind --quiet --tool=callgrind --callgrind-out-file="$out.ir" "$d/$name" "$d/$k.yu" >"$out.answer"
        if [[ $name != base ]]; then cmp "$out.answer" "$d/base-$k.answer"; fi
        callgrind_annotate --inclusive=yes --auto=no --threshold=99 "$out.ir" >"$out.txt"
        ir=$(awk '/:count::measured/ {gsub(/,/,"",$1); print $1}' "$out.txt")
        [[ $ir =~ ^[0-9]+$ ]]
        printf '%s\t%s\t%s\t%s\n' "$k" "$name" "$ir" "$(cat "$out.answer")"
    done
done

#!/usr/bin/env bash
set -euo pipefail
src=$(realpath "$1")
input=$(realpath "$2")
mkdir "$3"
d=$(realpath "$3")
first=$(realpath "$4")
second=$(realpath "$5")
cpu=$6
cd "$d"
export BIN="$d/bin" YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
cp "$src"/{build.sh,yuami.rs,timer.rs} .
if [[ -n ${MIMALLOC_HASH:-} ]]; then
    sed -i 's|^extern mimalloc$|deps+=(--extern "mimalloc=$(echo "$LIB"/build/mimalloc/"$MIMALLOC_HASH"/out/libmimalloc-*.rlib)")|' build.sh
fi
sed '/^my a0_ = clock::now()/,$d' "$input" >life.yu
echo 'say: f 5' >>life.yu
for tag in first second; do
    LIB="${!tag}" bash build.sh yuami "$tag"
    printf '%s\n' life run run run run run observe end |
        taskset -c "$cpu" valgrind --quiet --tool=callgrind --callgrind-out-file="$tag.ir" \
            "$BIN/$tag" >"$tag.out"
    awk -F'\t' 'NR >= 3 && NR <= 7 { if ($3 != 766) exit 1; n++ } END { if (n != 5) exit 1 }' "$tag.out"
    callgrind_annotate --threshold=95 --auto=no "$tag.ir" >"$tag.txt"
    grep '^totals:' "$tag.ir"
done

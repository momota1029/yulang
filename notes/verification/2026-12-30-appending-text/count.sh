#!/usr/bin/env bash
set -euo pipefail
ulimit -s 65536
export YUAMI_CACHE=off YULANG_CACHE=off
gen=$(realpath "$1")
mkdir "$2"
d=$(realpath "$2")
for n in 1000 3000 12000; do
    sed -e '/^my a0_ = clock::now()/d' -e '/^my b0_ = clock::now()/,$d' \
        "$gen/$n/ev/concat.yu" >"$d/$n.yu"
    python3 -B -c "print(sum(len(str(i))+1 for i in range($n)))" >"$d/$n.out"
done
for side in base after; do
    if [[ $side == base ]]; then lib=$3; else lib=$4; fi
    bash notes/verification/2026-12-29-word-counts/link.sh \
        notes/verification/2026-12-30-reuse-integers/count.rs "$lib" "$d/$side"
    "$d/$side" "$d"/{1000,3000,12000}.yu >"$d/$side.tsv"
    cat "$d/$side.tsv"
done

#!/usr/bin/env bash
# Follow cli.py with a three-way comparison using the same source paths.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
d=$(realpath "$1")
export YUMARK_FONTS="$d/fonts" SOURCE_DATE_EPOCH=1800000000
unset YULANG_CACHE YUAMI_CACHE YUMARK_BODY_FONTS
for name in math paper; do
    (
        cd "$d/cli/$name"
        export XDG_CACHE_HOME="$PWD/shared"
        mkdir -m700 shared
        sed -i 's/Notes on sequences/Notes on intervals/' article.yu
        "$d/shared" article.yu -o shared.pdf
        cache=(shared/yulang/checked/*.yuc)
        test -f "${cache[0]}"
        touch -d @1000000000 "${cache[0]}"
    )
done
RESTART=1 python3 -B "$here/cli.py" "$d" cli 3 before bit shared

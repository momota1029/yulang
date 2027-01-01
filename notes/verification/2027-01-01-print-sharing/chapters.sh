#!/usr/bin/env bash
# A manuscript with three chapter imports still uses the ordinary compiler.
set -euo pipefail
export SOURCE_DATE_EPOCH=1800000000 LC_ALL=C YUMARK_FONTS="$1/fonts"
export XDG_CACHE_HOME="$1/chapters-cache"
unset YUMARK_BODY_FONTS YUAMI_CACHE YULANG_CACHE
mkdir -m 700 "$XDG_CACHE_HOME"
src=examples/yumark_article/en/main.yu
dest="$1/chapters.pdf"
YUAMI_CACHE=off timeout 120 "$2" "$src" -o "$dest"
mv -- "$dest" "$1/plain.pdf"
timeout 120 "$2" "$src" -o "$dest"
cmp -- "$1/plain.pdf" "$dest"
sha256sum < "$dest"
find "$XDG_CACHE_HOME" -name '*.yuc' -printf '%s bytes saved\n'

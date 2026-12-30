#!/usr/bin/env bash
set -euo pipefail
src=$(realpath "$1")
first=$(realpath "$3")
second=$(realpath "$4")
cpu=$5
mkdir "$2"
cd "$2"
ulimit -s 65536
export BIN="$PWD/bin"
mkdir "$BIN" unicode
cp "$src"/{build.sh,node.cjs,measure.py,cpu.py,native.rs,timer.rs,yuami.rs} .
cp "$src"/unicode/{cases.py,*.yu,reference.*,native.rs} unicode/
if [[ -n ${MIMALLOC_HASH:-} ]]; then
    sed -i 's|^extern mimalloc$|deps+=(--extern "mimalloc=$(echo "$LIB"/build/mimalloc/"$MIMALLOC_HASH"/out/libmimalloc-*.rlib)")|' build.sh
fi
LIB="$first" bash build.sh yuami first
LIB="$second" bash build.sh yuami second
LIB="$first" bash build.sh unicode unicode_segmentation
python3 -B measure.py unicode paired --cpu "$cpu" --revision positions --yu first --second second --samples 11

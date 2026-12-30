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
mkdir "$BIN" algorithms
cp "$src"/{build.sh,timer.h,node.cjs,measure.py,cpu.py,native.rs,timer.rs,yuami.rs} .
cp "$src"/algorithms/{cases.py,*.yu,reference.*,native.rs} algorithms/
if [[ -n ${MIMALLOC_HASH:-} ]]; then
    sed -i 's|^extern mimalloc$|deps+=(--extern "mimalloc=$(echo "$LIB"/build/mimalloc/"$MIMALLOC_HASH"/out/libmimalloc-*.rlib)")|' build.sh
fi
LIB="$first" bash build.sh yuami first
LIB="$second" bash build.sh yuami second
LIB="$first" bash build.sh algorithms
cc -O3 algorithms/reference.c -o "$BIN/algorithms-c"
python3 -B measure.py algorithms paired --cpu "$cpu" --revision outer_arrays --yu first --second second --samples 11

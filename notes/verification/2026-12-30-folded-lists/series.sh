# Compare two builds with the external rolling and prefix examples.
set -euo pipefail
src=$(realpath "$1")
mkdir "$2"
work=$(realpath "$2")
first=$(realpath "$3")
second=$(realpath "$4")
cpu=$5
label=$6
cd "$work"
ulimit -s 65536
export BIN="$work/bin"
mkdir "$BIN" prefix series
cp "$src"/{build.sh,node.cjs,measure.py,cpu.py,native.rs,timer.rs,yuami.rs} .
cp "$src"/series/{cases.py,*.yu,reference.*,native.rs} series/
cp "$src"/prefix/{cases.py,*.yu} prefix/
if [[ -n ${MIMALLOC_HASH:-} ]]; then
    sed -i 's|^extern mimalloc$|deps+=(--extern "mimalloc=$(echo "$LIB"/build/mimalloc/"$MIMALLOC_HASH"/out/libmimalloc-*.rlib)")|' build.sh
fi
LIB="$first" bash build.sh yuami first
LIB="$second" bash build.sh yuami second
LIB="$first" bash build.sh series
for suite in series prefix; do
    python3 -B measure.py "$suite" paired --cpu "$cpu" --revision "$label" --yu first --second second --samples 9
done

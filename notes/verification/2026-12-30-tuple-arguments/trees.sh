# Compare two builds with the external persistent and local AVL examples.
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
mkdir "$BIN" avl collections
cp "$src"/{build.sh,build-ml.sh,measure.py,cpu.py,native.rs,node.cjs,ocaml.ml,timer.rs,yuami.rs} .
cp "$src"/collections/{cases.py,*.yu,reference.*,native.rs} collections/
cp "$src"/avl/{cases.py,*.yu} avl/
if [[ -n ${MIMALLOC_HASH:-} ]]; then
    sed -i 's|^extern mimalloc$|deps+=(--extern "mimalloc=$(echo "$LIB"/build/mimalloc/"$MIMALLOC_HASH"/out/libmimalloc-*.rlib)")|' build.sh
fi
LIB="$first" bash build.sh yuami first
LIB="$second" bash build.sh yuami second
LIB="$first" bash build.sh collections
bash build-ml.sh collections
for suite in collections avl; do
    python3 -B measure.py "$suite" paired --cpu "$cpu" --revision "$label" --yu first --second second --samples 9
done

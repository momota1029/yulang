# Compare two libraries with an unmodified copy of the external suite.
set -euo pipefail
origin=$(realpath "$1")
mkdir "$2"
work=$(realpath "$2")
suite=$3
first=$(realpath "$4")
second=$(realpath "$5")
cpu=$6
python=$(command -v "$7")
ulimit -s 65536
export BIN="$work/bin"
mkdir "$BIN" "$work/$suite"
cp "$origin"/{build.sh,build-go.sh,go.txt,measure.py,cpu.py,native.rs,node.cjs,timer.h,timer.rs,yuami.rs} "$work"
shopt -s nullglob
cp "$origin/$suite"/{cases.py,*.yu,reference.*,native*.rs} "$work/$suite"
cd "$work"
# A target directory may contain both dev and release allocator builds.
# Keep only the selected release build on the runner's extern line.
if [[ -n ${MIMALLOC_HASH:-} ]]; then
    sed -i 's|^extern mimalloc$|deps+=(--extern "mimalloc=$(echo "$LIB"/build/mimalloc/"$MIMALLOC_HASH"/out/libmimalloc-*.rlib)")|' build.sh
fi
LIB="$first" bash build.sh yuami first
LIB="$second" bash build.sh yuami second
case $suite in
    logs)
        LIB="$second" bash build.sh logs regex
        bash build-go.sh logs ;;
    state) ;;
    simulation)
        LIB="$first" bash build.sh simulation
        bash build-go.sh simulation
        gcc -Wall -Wextra -Werror -O3 -ffp-contract=off simulation/reference.c -o "$BIN/simulation-c" ;;
    *) exit 2 ;;
esac
"$python" -B measure.py "$suite" paired --cpu "$cpu" --revision "$8" --yu first --second second --samples 9

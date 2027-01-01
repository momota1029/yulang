set -euo pipefail
d=$PWD/notes/verification/2026-12-30-print-ready
target=$(realpath "$1")/release
input=$(realpath "$2")
dest=$(realpath "$3")
lib=$(find "$target/build/yu-core" -name "libyu_core-*.rlib" -print -quit)
mkdir "$dest"
ln -s "$lib" "$dest/libyu_core.rlib"
ln -s "$target/build" "$dest/build"
bash "$d/build.sh" "$dest" "$dest/ready" --cfg print_cache
cd "$input"
ulimit -s 65536
unset YUAMI_CACHE YULANG_CACHE
XDG_CACHE_HOME="$dest/cache" taskset -c 2 "$dest/ready" >"$dest/out"
head -n1 "$dest/out"

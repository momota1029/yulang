# Compare every output element, including endpoints of each shifted slice.
set -euo pipefail
d=$(realpath "${1:?report}")
shift
ulimit -s 65536
export YUAMI_CACHE=off YULANG_CACHE=off
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
python3 -B "$d/windows.py" --full "$dir" 200000
for src in "$dir"/*.yu; do
    for exe in "$@"; do
        timeout 130 "$exe" "$src" >"$dir/actual"
        cmp "${src%.yu}.out" "$dir/actual"
    done
    echo "$(basename "$src") $(wc -c <"$dir/actual") $(sha256sum "$dir/actual"|cut -d' ' -f1)"
done

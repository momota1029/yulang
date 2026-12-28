# Compare both output columns in full with an independent computation.
set -euo pipefail
d=$(realpath "${1:?report directory}")
shift
ulimit -s 65536
export YUAMI_CACHE=off YULANG_CACHE=off
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
python3 -B "$d/project.py" --full "$dir"
for src in "$dir"/*.yu; do
    for bin in "$@"; do
        timeout 90 "$bin" "$src" >"$dir/actual"
        cmp "$dir/actual" "${src%.yu}.out"
    done
    echo "$(basename "$src") $(wc -c <"$dir/actual") $(sha256sum "$dir/actual" | cut -d' ' -f1)"
done

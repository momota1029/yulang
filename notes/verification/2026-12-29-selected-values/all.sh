# Compare every selected value (including the previously accumulated elements).
set -euo pipefail
d=$(realpath "${1:?report directory}")
shift
ulimit -s 65536
export YUAMI_CACHE=off YULANG_CACHE=off
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
python3 -B "$d/pair.py" "$scratch" --full
for src in "$scratch"/*.yu;do
    for exe in "$@";do
        timeout 90 "$exe" "$src" >"$scratch/got"
        cmp "${src%.yu}.out" "$scratch/got"
    done
    echo "$(basename "$src") $(wc -c <"$scratch/got") $(sha256sum "$scratch/got" | cut -d' ' -f1)"
done

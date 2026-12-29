# Run the counters separately from the measured invocations.
set -euo pipefail
d=$(dirname "$(realpath "$0")")
out=$1
root=$(realpath "$2")
shift 2
deps=()
for dir in "$root"/build/*/*/out "$root/deps"; do
    if [[ -d $dir ]]; then deps+=(-L "dependency=$dir"); fi
done
export YUAMI_CACHE=off YULANG_CACHE=off
rustc --edition 2024 -O "$d/counters.rs" "${deps[@]}" --extern "yu_core=$root/libyu_core.rlib" -o "$out"
"$out" "$@"

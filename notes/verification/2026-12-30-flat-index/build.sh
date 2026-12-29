# Compile the repeated execution probe against each measured release library.
set -euo pipefail
d=$(cd "$(dirname "$0")"; pwd)
lib=$1
out=$2
shift 2
deps=()
for dir in "$lib"/build/*/*/out "$lib/deps"; do
    [[ ! -d $dir ]] || deps+=(-L "dependency=$dir")
done
rustc --edition=2024 -O "$d/${PROBE:-run}.rs" "$@" "${deps[@]}" --extern "yu_core=$lib/libyu_core.rlib" -o "$out"

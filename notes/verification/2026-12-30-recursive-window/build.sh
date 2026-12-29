set -euo pipefail
root=$1; folder=$2
mkdir -p "$folder"
dirs=()
for dir in "$root"/build/*/*/out "$root/deps"; do
    if [[ -d $dir ]]; then dirs+=(-L "dependency=$dir"); fi
done
mapfile -t binary < <(find -L "$root"/build -type f -name 'libnum_bigint-*.rlib')
if [[ ${#binary[@]} == 0 ]]; then binary=("$root"/deps/libnum_bigint-*.rlib); fi
test "${#binary[@]}" -eq 1
rustc --edition 2024 -O "$(dirname "$0")/linear.rs" "${dirs[@]}" --extern "num_bigint=${binary[0]}" -o "$folder/linear"

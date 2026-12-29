set -eu
src=$1;root=$2;out=$3
dirs=()
for dir in "$root"/build/*/*/out "$root/deps";do
    if [[ -d $dir ]];then dirs+=(-L "dependency=$dir");fi
done
rustc --edition 2024 -O "$src" "${dirs[@]}" --extern "yu_core=$root/libyu_core.rlib" -o "$out"

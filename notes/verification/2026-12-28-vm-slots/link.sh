set -eu -o pipefail
w=$1
version=$2
dir="$w/target-$version/release/build"
dep=()
for folder in "$dir"/*/*/out; do dep+=(-L "dependency=$folder"); done
for name in yu_core mimalloc rustybuzz krilla; do
    file=$(find "$dir" -name "lib$name-*.rlib" -print -quit)
    test -n "$file"
    dep+=(--extern "$name=$file")
done
export ALLOCATOR_RS="$w/allocator-$version.rs"
sed -n -e '/^use std::alloc/p' -e '/^use std::sync::atomic/p' \
    -e '/^#\[global_allocator\]/,/^fn main()/ { /^fn main()/!p; }' \
    notes/verification/2026-12-27-inference-storage/count.rs > "$ALLOCATOR_RS"
rustc --edition 2024 -C opt-level=3 "$w/run.rs" "${dep[@]}" -o "$w/run-$version"
rustc --edition 2024 -C opt-level=3 "$w/run.rs" "${dep[@]}" --cfg count -o "$w/count-$version"

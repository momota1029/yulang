# Shared by the two measurement scripts. The caller sets p, w, source_root and target.
unset MIMALLOC_ALLOW_THP MIMALLOC_PURGE_DELAY
h=$(mktemp -d "$w/workers.XXXXXXXX")
cp "$p/../2026-12-28-vm-slots/run.rs" "$h/run.rs"
ln -s "$source_root/crates/yu-core/examples/math_pdf/measure.rs" "$h/measure.rs"
ln -s "$source_root/crates/yu-core/examples/math_pdf/measure" "$h/measure"
dir="$target/release/build"
deps=()
for path in "$dir"/*/*/out; do deps+=(-L "dependency=$path"); done
for name in mimalloc krilla rustybuzz libc serde serde_json; do
    lib=$(find "$dir" -name "lib$name-*.rlib" -print -quit)
    test -f "$lib"
    deps+=(--extern "$name=$lib")
done
export ALLOCATOR_RS="$h/allocator.rs"
sed -n -e '/^use std::alloc/p' -e '/^use std::sync::atomic/p' \
    -e '/^#\[global_allocator\]/,/^fn main()/ { /^fn main()/!p; }' \
    "$p/../2026-12-27-inference-storage/count.rs" > "$ALLOCATOR_RS"

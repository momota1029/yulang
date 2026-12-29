#!/usr/bin/env bash
# Invoke at the repository root after building math_pdf in a fresh target.
set -eu -o pipefail
w=$(realpath "$1")
version=$2
dir="$w/target-$version/release/build"
notes=notes/verification
n="$notes/2026-12-27-rowan-comparison"
r="$notes/2026-12-27-inference-storage"
v="$notes/2026-12-27-manuscript-compile"
dep=()
for d in "$dir"/*/*/out; do dep+=(-L "dependency=$d"); done
for name in yu_core mimalloc libc yu_syntax; do
    file=$(find "$dir" -name "lib$name-*.rlib" -print -quit)
    test -n "$file"
    dep+=(--extern "$name=$file")
done
# Share the exact MiMalloc instrumentation between both probes.
export ALLOCATOR_RS="$w/allocator-$version.rs"
sed -n -e '/^use std::alloc/p' -e '/^use std::sync::atomic/p' \
    -e '/^#\[global_allocator\]/,/^fn main()/ { /^fn main()/!p; }' "$r/count.rs" > "$ALLOCATOR_RS"
compile() {
    local file=$1 name=$2
    shift 2
    rustc --edition 2024 -C opt-level=3 "$file" "${dep[@]}" "$@" -o "$w/$name-$version"
}
tree=rowan
if [[ $version == after || $version == flat || $version == tuned ]]; then tree=yu_index_tree; fi
file=$(find "$dir" -name "lib$tree-*.rlib" -print -quit)
compile "$n/positions.rs" positions --test --extern "tree=$file"
compile "$n/cst.rs" cst
compile "$n/edit.rs" edit
compile "$n/edit.rs" edit-count --cfg count
compile "$n/edit.rs" setup-count --cfg count --cfg setup_count
compile "$v/compile.rs" compile --cfg cpu
compile "$r/count.rs" count
compile "$notes/2026-12-27-align-products/inspect.rs" inspect
compile "$notes/2026-12-27-incremental-scans/series.rs" series

# Isolate the largest request in a separate build. This instrumentation
# is absent from both the timing and regular memory probes.
compile "$n/open.rs" open
probe="$w/largest-$version.rs"
sed -e '/^static BYTES:/a static LARGEST: AtomicUsize = AtomicUsize::new(0);' \
    -e '/^        BYTES.fetch_add/a\        LARGEST.fetch_max(new, Relaxed);' \
    "$ALLOCATOR_RS" > "$probe"
export ALLOCATOR_RS="$probe"
compile "$n/open.rs" open-count --cfg count
compile "$n/edit.rs" edit-largest --cfg count --cfg largest

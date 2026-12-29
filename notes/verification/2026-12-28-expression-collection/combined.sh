# measure.sh sets W and d. Only the crate disambiguators are overridden.
set -eu -o pipefail
for v in before stages; do
    (cd "$W/$v" && cargo rustc --locked --offline --release -j 6 -p yu-core \
        --lib --features syntax,pdf -- "-Cmetadata=expr_$v")
    cp "$CARGO_TARGET_DIR/release/libyu_core.rlib" "$W/lib$v.rlib"
done
dir="$CARGO_TARGET_DIR/release/build"
dep=()
for folder in "$dir"/*/*/out; do dep+=(-L "dependency=$folder"); done
for name in mimalloc libc; do
    file=$(find "$dir" -name "lib$name-*.rlib" -print -quit)
    test -n "$file"
    dep+=(--extern "$name=$file")
done
rustc --edition 2024 -C opt-level=3 "$d/combined.rs" "${dep[@]}" \
    --extern "before=$W/libbefore.rlib" --extern "stages=$W/libstages.rlib" -o "$W/combined"
cd "$W/before"
/usr/bin/time -f %e -o "$W/combined.time" timeout 120 taskset -c 8 "$W/combined" > "$W/combined.csv"
MIMALLOC_PURGE_DELAY=-1 /usr/bin/time -f %e -o "$W/combined-retain.time" \
    timeout 120 taskset -c 8 "$W/combined" > "$W/combined-retain.csv"

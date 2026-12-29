# measure.sh sets d and W and selects the temporary checkout.
set -eu -o pipefail
python3 -B "$d/paired.py"
git diff > "$W/paired.patch"
cargo build --offline --locked -j 6 --release -p yu-core --features syntax,pdf --example math_pdf
git apply -R "$W/paired.patch"
dir="$CARGO_TARGET_DIR/release/build"
dep=()
for folder in "$dir"/*/*/out; do dep+=(-L "dependency=$folder"); done
for name in yu_core mimalloc; do
    file=$(find "$dir" -name "lib$name-*.rlib" -print -quit)
    test -n "$file"
    dep+=(--extern "$name=$file")
done
rustc --edition 2024 -C opt-level=3 "$d/paired.rs" "${dep[@]}" -o "$W/paired"
cd "$W/before"
/usr/bin/time -f %e -o "$W/paired.time" timeout 120 taskset -c 8 "$W/paired" > "$W/paired.csv"
MIMALLOC_ALLOW_THP=0 /usr/bin/time -f %e -o "$W/paired-no-thp.time" \
    timeout 120 taskset -c 8 "$W/paired" > "$W/paired-no-thp.csv"

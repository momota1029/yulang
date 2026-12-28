# From the repository root. The temporary directory retains the raw profiles.
set -eu -o pipefail
ulimit -s 65536
d=$(realpath notes/verification/2026-12-28-expression-collection)
prev=$(realpath notes/verification/2026-12-28-private-scalars)
W=$(mktemp -d)
export W YULANG_CACHE=off YUMARK_FONTS="$W/fonts" CARGO_PROFILE_DEV_DEBUG=0
echo "output $W"
unset MIMALLOC_ALLOW_THP MIMALLOC_PURGE_DELAY
mkdir "$YUMARK_FONTS"
for font in latinmodern-math.otf HaranoAjiMincho-Regular.otf HaranoAjiGothic-Medium.otf; do
    ln -s "$(kpsewhich "$font")" "$YUMARK_FONTS/$font"
done

measure_release() {
    local v=$1
    cargo build --offline --locked -j 6 --release -p yu-core --features syntax,pdf --example math_pdf
    cp "$CARGO_TARGET_DIR/release/examples/math_pdf" "$W/$v-pdf"
    local dir="$CARGO_TARGET_DIR/release/build"
    local dep=()
    for folder in "$dir"/*/*/out; do dep+=(-L "dependency=$folder"); done
    for name in yu_core mimalloc; do
        file=$(find "$dir" -name "lib$name-*.rlib" -print -quit)
        test -n "$file"
        dep+=(--extern "$name=$file")
    done
    rustc --edition 2024 -C opt-level=3 notes/verification/2026-12-27-inference-storage/count.rs \
        "${dep[@]}" -o "$W/count-$v"
    cd "$W/before"
    for t in paths graphics; do
        src="examples/yumark_$t/main.yu"
        dest="$W/$t-$v"
        /usr/bin/time -o "$dest.alloc-time" -f %e timeout 60 taskset -c 8 "$W/count-$v" "$src" > "$dest.alloc"
        "$W/$v-pdf" --flow "$src" "$dest.pdf"
        "$W/$v-pdf" --html "$src" "$dest.html"
        for ext in pdf html; do cmp "$W/$t-before.$ext" "$dest.$ext"; done
        /usr/bin/time -o "$dest.time" -f %e timeout 90 taskset -c 12 valgrind --tool=callgrind \
            --callgrind-out-file="$dest.cg" "$W/$v-pdf" --timings --flow "$src" "$dest.cg.pdf" 2> "$dest.log"
        cmp "$W/$t-before.pdf" "$dest.cg.pdf"
        callgrind_annotate --inclusive=yes --auto=no --threshold=100 "$dest.cg" > "$dest.cg-text"
    done
}

check_results() {
    local v=$1
    python3 -B "$prev/image.py"
    git diff > "$W/$v.patch"
    cargo build --locked --offline -j 3 -p yu-core --features syntax,pdf --example math_pdf
    git apply -R "$W/$v.patch"
    for t in paths graphics; do
        out="$W/$t-$v"
        YU_IMAGE="$out.image" timeout 60 "$CARGO_TARGET_DIR/debug/examples/math_pdf" \
            --flow "examples/yumark_$t/main.yu" "$out.image.pdf" 2>"$out.image-log"
        cmp "$W/$t-before.pdf" "$out.image.pdf"
        cmp "$W/$t-before.image" "$out.image"
    done
    local dir="$CARGO_TARGET_DIR/debug/build"
    local dep=()
    for folder in "$dir"/*/*/out; do dep+=(-L "dependency=$folder"); done
    file=$(find "$dir" -name 'libyu_core-*.rlib' -print -quit)
    test -n "$file"
    for src in 2026-12-28-product-inputs/joins 2026-12-28-propagation/expressions 2026-12-28-expression-walks/signatures; do
        out="$W/${src##*/}-$v"
        rustc --edition 2024 "notes/verification/$src.rs" "${dep[@]}" --extern "yu_core=$file" -o "$out"
        YU_IMAGE="$out.image" timeout 120 "$out" > "$out.txt" 2>"$out.log"
        cmp "$W/${src##*/}-before.txt" "$out.txt"
    done
    if [[ "$v" == before || "$v" == stages ]]; then
        out="$W/heads-$v"
        rustc --edition 2024 "$d/heads.rs" "${dep[@]}" --extern "yu_core=$file" -o "$out"
        YU_IMAGE="$out.image" timeout 120 "$out" > "$out.txt" 2>"$out.log"
        cmp "$W/heads-before.txt" "$out.txt"
    fi
}

for v in before after emit stages; do
    case "$v" in
        before) rev=2ea1032779 ;;
        after) rev=308bf94ef9 ;;
        emit) rev=94b4133693 ;;
        stages) rev=f0af2c6f30 ;;
    esac
    git worktree add --detach "$W/$v" "$rev"
    export CARGO_TARGET_DIR="$W/target-$v"
    (cd "$W/$v" && measure_release "$v")
    (cd "$W/$v" && check_results "$v")
done
python3 -B "$d/profile.py" "$W" before after emit stages > "$W/profile.jsonl"

timeout 120 taskset -c 8 python3 -B "$prev/bench.py" "$W" > "$W/times.jsonl"
timeout 120 taskset -c 8 python3 -B "$d/times.py" "$W" > "$W/stages-times.jsonl"

# The probe instruments the first two optimizations in the same executable.
export CARGO_TARGET_DIR="$W/target-after"
(cd "$W/after" && export d && bash "$d/paired.sh")
export CARGO_TARGET_DIR="$W/target-stages"
(export d && bash "$d/combined.sh")
python3 -B "$d/summary.py" "$W"
for v in before after emit stages; do
    git worktree remove "$W/$v"
done

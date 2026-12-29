# From the repository root. The temporary directory retains the raw profiles.
set -eu -o pipefail
ulimit -s 65536
d=$(realpath notes/verification/2026-12-28-default-shapes)
prev=$(realpath notes/verification/2026-12-28-private-scalars)
W=$(mktemp -d)
export W YULANG_CACHE=off YUMARK_FONTS="$W/fonts" CARGO_PROFILE_DEV_DEBUG=0
echo "output $W"
unset MIMALLOC_ALLOW_THP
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
}

git worktree add --detach "$W/before" 2c59a7e726
git worktree add --detach "$W/after" 2c59a7e726
# Hold the intervening indexed-write changes constant across both builds.
git diff 226169c052^ 226169c052 -- crates/yu-core/src > "$W/solver.patch"
git -C "$W/after" apply --index "$W/solver.patch"
for v in before after; do
    export CARGO_TARGET_DIR="$W/target-$v"
    (cd "$W/$v" && measure_release "$v")
    (cd "$W/$v" && check_results "$v")
done
timeout 120 taskset -c 8 python3 -B "$prev/bench.py" "$W" > "$W/times.jsonl"
sed 's/range(7)/range(5)/' "$prev/bench.py" > "$W/no-thp.py"
MIMALLOC_ALLOW_THP=0 timeout 120 taskset -c 8 python3 -B "$W/no-thp.py" "$W" > "$W/no-thp.jsonl"
python3 -B "$d/profile.py" "$W" > "$W/profile.jsonl"
(cd "$W/after" && export d && bash "$d/paired.sh")
git worktree remove "$W/before"
git -C "$W/after" apply --index -R "$W/solver.patch"
git worktree remove "$W/after"

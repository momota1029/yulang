# Run from the repository root. Keep counters in separate worktrees.
set -eu -o pipefail
ulimit -s 65536
d=$(realpath notes/verification/2026-12-28-private-scalars)
W=$(mktemp -d)
export W
echo "output $W"
export YULANG_CACHE=off YUMARK_FONTS="$W/fonts" CARGO_PROFILE_DEV_DEBUG=0
mkdir "$YUMARK_FONTS"
for font in latinmodern-math.otf HaranoAjiMincho-Regular.otf HaranoAjiGothic-Medium.otf; do
    ln -s "$(kpsewhich "$font")" "$YUMARK_FONTS/$font"
done

measure_release() {
    local v=$1
    export CARGO_TARGET_DIR="$W/target-$v"
    cargo build --locked --release -j 6 -p yu-core --features syntax,pdf --example math_pdf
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

check_images() {
    local v=$1
    export CARGO_TARGET_DIR="$W/record-$v"
    python3 -B "$d/image.py"
    git diff > "$W/$v.patch"
    cargo build --locked -j 2 -p yu-core --features syntax,pdf --example math_pdf
    git apply -R "$W/$v.patch"
    cd "$W/before"
    for t in paths graphics; do
        out="$W/$t-$v"
        YU_IMAGE="$out.image" /usr/bin/time -f %e -o "$out.image-time" timeout 60 \
            "$CARGO_TARGET_DIR/debug/examples/math_pdf" --flow "examples/yumark_$t/main.yu" \
            "$out.image.pdf" 2> "$out.image-log"
        cmp "$W/$t-before.pdf" "$out.image.pdf"
        cmp "$W/$t-before.image" "$out.image"
    done
}

git worktree add --detach "$W/before" cded11b063
git worktree add --detach "$W/after" 4175b5eb34
for v in before after; do
    (cd "$W/$v" && measure_release "$v")
    git worktree add --detach "$W/check-$v" "$(git -C "$W/$v" rev-parse HEAD)"
    (cd "$W/check-$v" && check_images "$v")
    git worktree remove "$W/check-$v"
done
/usr/bin/time -o "$W/bench.time" -f %e timeout 120 taskset -c 8 \
    python3 -B "$d/bench.py" "$W" > "$W/times.jsonl"
python3 -B "$d/profile.py" "$W" > "$W/profile.jsonl"
git worktree remove "$W/before"
git worktree remove "$W/after"

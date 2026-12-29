# Run from the project root in Bash. CPU numbers and fonts match the recorded host.
set -euo pipefail
ulimit -s 65536
d=$(realpath notes/verification/2026-12-28-name-lookup)
n="$d/../2026-12-28-expression-collection"
end=$(git rev-parse "${1:?pass the last Rust implementation commit}^{commit}")
mode=${2:-full}
common=()
undo=()
tasks=(paths graphics)
case "$mode" in
    full)
        base=cfb5659b74007548edd9890487728a3de0f7b129
        tasks+=(flat linked mixed records many shadow idle crowded local7 prefix7)
        ;;
    integrated) base=53cffb001e0da15b11a82795b1169ecb9ef5d8b1 ;;
    cumulative)
        # Both copies have the same libraries and unrelated changes.
        # Supply the implementation ranges in reverse chronological order.
        base=$end
        mode=compare
        undo=("${@:3}")
        (( ${#undo[@]} > 0 )) || exit 2
        ;;
    layered)
        # Apply shared implementation ranges to both archives first.
        mode=compare
        base=$(git rev-parse "${3:?base revision}^{commit}")
        start=$(git rev-parse "${4:?first implementation commit}^{commit}")
        common=("${@:5}")
        (( ${#common[@]} > 0 )) || exit 2
        ;;
    compare)
        # Apply a contiguous set of implementation commits to the specified base.
        base=$(git rev-parse "${3:?base revision}^{commit}")
        start=$(git rev-parse "${4:?first implementation commit}^{commit}")
        for task in "${@:5}"; do
            [[ $task =~ ^[[:alnum:]_]+$ ]] || exit 2
            tasks+=("$task")
        done
        ;;
    *) exit 2 ;;
esac
if (( ${#undo[@]} == 0 )); then
    if [[ $mode != compare ]]; then
        start=$(git log -1 --format=%H --fixed-strings --grep='Filter absent spellings before lexical and declaration lookups' "$end")
    fi
    test -n "$start"
    git merge-base --is-ancestor "$start" "$end"
fi
W=$(realpath "$(mktemp -d)")
echo "Workspace $W"
export YUAMI_CACHE=off YULANG_CACHE=off YUMARK_FONTS="$W/fonts" CARGO_PROFILE_DEV_DEBUG=0
export CARGO_TARGET_DIR="$W/target" CARGO_NET_OFFLINE=true
unset MIMALLOC_ALLOW_THP MIMALLOC_PURGE_DELAY
mkdir "$W/fonts" "$W/before" "$W/after"
for f in latinmodern-math.otf HaranoAjiMincho-Regular.otf HaranoAjiGothic-Medium.otf; do
    ln -s "$(kpsewhich "$f")" "$W/fonts/$f"
    test -s "$W/fonts/$f"
done
for v in before after; do git archive "$base" | tar -x -C "$W/$v"; done
range_patch() {
    local range=$1 upper=$2 a b
    [[ $range == *..* ]] || exit 2
    a=$(git rev-parse --verify --end-of-options "${range%%..*}^{commit}")
    b=$(git rev-parse --verify --end-of-options "${range#*..}^{commit}")
    git merge-base --is-ancestor "$a" "$b"
    git merge-base --is-ancestor "$b" "$upper"
    # Include the private bundled-tree writer as well as the native compositor.
    git diff --binary "$a" "$b" -- crates/yu-core/{src,build,examples/math_pdf}
}
for range in "${common[@]}"; do
    range_patch "$range" "$start^" > "$W/common.patch"
    for v in before after; do git -C "$W/$v" apply --no-index "$W/common.patch"; done
done
if (( ${#undo[@]} )); then
    for range in "${undo[@]}"; do
        range_patch "$range" "$end" | git -C "$W/before" apply --no-index --reverse
    done
else
    paths=(crates/yu-core/src)
    if [[ $mode == compare ]]; then paths+=(crates/yu-core/{build,examples/math_pdf}); fi
    git diff --binary "$start^" "$end" -- "${paths[@]}" > "$W/code.patch"
    git -C "$W/after" apply --no-index "$W/code.patch"
fi
python3 -B "$d/inputs.py" "$W"
args=(--locked --offline -j5 -p yu-core --features syntax,pdf)
deps_for() {
    local dir="$CARGO_TARGET_DIR/$1/build" name f
    deps=()
    for f in "$dir"/*/*/out; do deps+=(-L "dependency=$f"); done
    for name in yu_core mimalloc libc serde serde_json; do
        f=$(find "$dir" -name "lib$name-*.rlib" -print -quit)
        test -f "$f"
        deps+=(--extern "$name=$f")
    done
}
for v in before after; do
    version=base
    if [[ $v == after ]]; then
        version=seventh
        (
            cd "$W/before"
            cargo clean -p yu-core --offline --locked --profile release
            cargo clean -p yu-core --offline --locked --profile dev
        )
    fi
    (
        cd "$W/$v"
        timeout 1500 cargo build "${args[@]}" --release --example math_pdf
        cp "$CARGO_TARGET_DIR/release/examples/math_pdf" "$W/$v-pdf"
        deps_for release
        for src in "$d"/{names,book}.rs "$n/heads.rs" "$d"/../{2026-12-27-inference-storage/count,2026-12-28-annotation-reuse/boundaries,2026-12-28-product-inputs/joins,2026-12-28-propagation/expressions,2026-12-28-expression-walks/signatures}.rs; do
            test_name=$(basename "$src" .rs)
            rustc --edition 2024 -C opt-level=3 "$src" "${deps[@]}" -o "$W/$v-$test_name"
            if [[ $test_name != count && $test_name != book ]]; then
                timeout 180 "$W/$v-$test_name" > "$W/$v-$test_name.txt"
                cmp "$W/before-$test_name.txt" "$W/$v-$test_name.txt"
            fi
        done
        rustc --edition 2024 -C opt-level=3 --cfg 'feature="pdf"' --cfg 'feature="syntax"' \
            crates/yu-core/examples/typeset.rs "${deps[@]}" -o "$W/$v-typeset"
        if [[ $mode == compare ]]; then
            lib=$(find "$CARGO_TARGET_DIR/release/build/yu-core" -name 'libyu_core-*.rlib' -print -quit)
            cp "$lib" "$W/lib$v.rlib"
        elif [[ $mode == full ]]; then
            timeout 1500 cargo rustc "${args[@]}" --release --lib -- "-Cmetadata=lookup_$version"
            cp "$CARGO_TARGET_DIR/release/libyu_core.rlib" "$W/lib$v.rlib"
        fi
        if [[ $v == before ]]; then
            find "$CARGO_TARGET_DIR/release/build"/{chasa-recover,yu-syntax,yumark-editor} \
                -name '*.rlib' -exec sha256sum {} + | sort > "$W/deps.sha"
        else
            sha256sum --check "$W/deps.sha"
        fi
        python3 -B "$d/../2026-12-28-private-scalars/image.py"
        if [[ $mode != compare && $v == after ]]; then python3 -B "$d/guards.py"; fi
        bins=()
        if [[ -f examples/yumark_layout3/main.yu ]]; then bins+=(--bin yuami); fi
        timeout 1200 cargo build --locked --offline -j2 -p yu-core --features syntax,pdf --example math_pdf "${bins[@]}"
        cp "$CARGO_TARGET_DIR/debug/examples/math_pdf" "$W/$v-debug"
        if (( ${#bins[@]} )); then cp "$CARGO_TARGET_DIR/debug/yuami" "$W/$v-cli"; fi
        deps_for debug
        rustc --edition 2024 "$d/names.rs" "${deps[@]}" -o "$W/$v-check"
    )
done

cd "$W/before"
for v in before after; do
    for task in "${tasks[@]}"; do
        out="$W/$task-$v"
        cg=(/usr/bin/time -o "$W/meter.tsv" -a -f "$task-$v-cg	%e	%x" timeout 140 nice -n 5 taskset -c 12 valgrind --tool=callgrind --callgrind-out-file="$out.cg")
        src="$W/$task.yu"
        if [[ $task == paths || $task == graphics ]]; then
            src="examples/yumark_$task/main.yu"
            "${cg[@]}" "$W/$v-pdf" --flow "$src" "$out.cg.pdf" 2>"$out.cg-log"
            timeout 120 "$W/$v-pdf" --flow "$src" "$out.pdf"
            timeout 120 "$W/$v-pdf" --html "$src" "$out.html"
            cmp "$out.cg.pdf" "$out.pdf"
            cmp "$W/$task-before.html" "$out.html"
        else
            "${cg[@]}" "$W/$v-count" "$src" > "$out.cg-alloc" 2>"$out.cg-log"
        fi
        /usr/bin/time -o "$W/meter.tsv" -a -f "$task-$v-alloc	%e	%x" timeout 90 nice -n 5 taskset -c 12 "$W/$v-count" "$src" > "$out.alloc"
        if [[ -e $out.cg-alloc ]]; then cmp "$out.cg-alloc" "$out.alloc"; fi
    done
    YU_IMAGE=/dev/null timeout 240 "$W/$v-check" > "$W/$v-checked.txt" 2>"$W/$v-checked.log"
    cmp "$W/before-names.txt" "$W/$v-checked.txt"
    for src in examples/yumark_*/main.yu; do
        task=${src#examples/yumark_}
        task=${task%/main.yu}
        out="$W/$task-$v"
        if [[ $task == layout3 ]]; then
            # The model exporter writes JSON. Its companion manuscript draws the page.
            YU_IMAGE="$out.models.image" timeout 150 "$W/$v-cli" "$src" >"$out.json" 2>"$out.json.log"
            python3 -m json.tool "$out.json" >/dev/null
            test -s "$out.models.image"
            cmp "$W/$task-before.models.image" "$out.models.image"
            cmp "$W/$task-before.json" "$out.json"
            YU_IMAGE=/dev/null timeout 150 "$W/$v-cli" test "${src%/*}/tests.yu" >"$out.tests" 2>&1
            src=${src%/*}/paper.yu
        fi
        if ! YU_IMAGE="$out.image" timeout 150 "$W/$v-debug" --flow "$src" "$out.debug.pdf" 2>"$out.debug.log"; then
            [[ $task == book ]] && grep -q 'flow command 1: unknown drawing command' "$out.debug.log" || exit 1
        fi
        test -s "$out.image"
        cmp "$W/$task-before.image" "$out.image"
        if [[ $task != book ]]; then
            cmp "$W/$task-before.debug.pdf" "$out.debug.pdf"
            if [[ -e $out.pdf ]]; then cmp "$out.pdf" "$out.debug.pdf"; fi
        fi
    done
    timeout 120 "$W/$v-book" "$W/book-$v"
    timeout 120 "$W/$v-typeset" --pdf "$W/fonts/HaranoAjiMincho-Regular.otf" \
        examples/yumark_book/book.json "$W/book-$v.pdf" < "$W/book-$v.paper"
    for ext in html paper pdf; do cmp "$W/book-before.$ext" "$W/book-$v.$ext"; done
done
python3 -B "$d/profile.py" "$W" "${tasks[@]}" > "$W/profile.jsonl"
if [[ $mode != full ]]; then exit 0; fi

# Compare the two uninstrumented libraries in one executable.
deps_for release
rustc --edition 2024 -C opt-level=3 "$n/combined.rs" "${deps[@]}" \
    --extern "before=$W/libbefore.rlib" --extern "stages=$W/libafter.rlib" -o "$W/combined"
timeout 240 taskset -c 8 "$W/combined" > "$W/combined.csv"
MIMALLOC_ALLOW_THP=0 timeout 240 taskset -c 8 "$W/combined" > "$W/combined-no-thp.csv"
timeout 250 taskset -c 8 python3 -B "$d/fresh.py" "$W" > "$W/fresh.csv"
for run in 1 2 3 4; do
    MIMALLOC_PURGE_DELAY=-1 timeout 240 taskset -c 8 "$W/combined" > "$W/retain-$run.csv"
done
awk 'NR==1 {print "run," $0} FNR==1 {n++;next} {print n "," $0}' \
    "$W"/retain-{1..4}.csv > "$W/combined-retain.csv"
python3 -B "$d/report.py" "$W"

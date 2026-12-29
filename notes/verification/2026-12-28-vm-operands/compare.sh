# Profile prepared source trees. The first tree must be called before.
set -euo pipefail
ulimit -s 65536
m=$(realpath notes/verification/2026-12-28-vm-operands)
p="$m/../2026-12-28-body-storage"
w=$(realpath "${1:?path containing before and the variants}")
shift
export CARGO_NET_OFFLINE=true CARGO_TARGET_DIR="$w/target"
export YUAMI_CACHE=off YULANG_CACHE=off YUMARK_FONTS="$w/fonts"
unset MIMALLOC_ALLOW_THP MIMALLOC_PURGE_DELAY
mkdir "$CARGO_TARGET_DIR" "$w/fonts"
for f in latinmodern-math.otf HaranoAjiMincho-Regular.otf HaranoAjiGothic-Medium.otf; do
    ln -s "$(kpsewhich "$f")" "$w/fonts/$f"
    test -s "$w/fonts/$f"
done
dir="$CARGO_TARGET_DIR/release/build"
for v in before "$@"; do
    (
        cd "$w/$v"
        if [[ $v != before ]]; then
            cargo clean --offline --locked -p yu-core --profile release
        fi
        timeout 1500 nice -n 11 taskset -c 2-7 cargo build --locked --offline -j3 --release \
            -p yu-core --features syntax,pdf --example math_pdf
        cp "$CARGO_TARGET_DIR/release/examples/math_pdf" "$w/$v-pdf"
        cp "$(find "$dir/yu-core" -name 'libyu_core-*.rlib' -print -quit)" "$w/lib$v.rlib"
        if [[ -d "$w/dense" && ( $v == before || $v == dense ) ]]; then
            mkdir "$w/$v-images"
            find "$dir/yu-core" -name '*.cst' -exec cp -t "$w/$v-images" {} +
        fi
        if [[ $v == before ]]; then
            find "$dir"/{chasa-recover,yu-syntax,yumark-editor} -name '*.rlib' -exec sha256sum {} + |
                sort > "$w/deps.sha"
            test -s "$w/deps.sha"
        else
            sha256sum --check --quiet "$w/deps.sha"
        fi
    )
    cd "$w/before"
    deps=(--extern "yu_core=$w/lib$v.rlib")
    for path in "$dir"/*/*/out; do deps+=(-L "dependency=$path"); done
    for name in mimalloc krilla rustybuzz libc serde serde_json; do
        lib=$(find "$dir" -name "lib$name-*.rlib" -print -quit)
        test -f "$lib"
        deps+=(--extern "$name=$lib")
    done
    for program in "$m/../2026-12-27-inference-storage/count.rs" "$m/../2026-12-28-effect-paths/handlers.rs"; do
        rustc --edition 2024 -C opt-level=3 "$program" "${deps[@]}" -o "$w/$v-$(basename "$program" .rs)"
    done
    timeout 180 "$w/$v-handlers" > "$w/$v-handlers.txt"
    cmp "$w/before-handlers.txt" "$w/$v-handlers.txt"
    for task in paths graphics; do
        out="$w/$task-$v"
        src="examples/yumark_$task/main.yu"
        meter=(/usr/bin/time -a -o "$w/meter.tsv" -f)
        "${meter[@]}" "$task-$v-cg\t%e\t%x" timeout 185 nice -n 8 taskset -c 12 valgrind \
            --tool=callgrind --callgrind-out-file="$out.cg" "$w/$v-pdf" --flow "$src" "$out.cg.pdf" \
            2>"$out.cg-log"
        cmp "$w/$task-before.cg.pdf" "$out.cg.pdf"
        "${meter[@]}" "$task-$v-alloc\t%e\t%x" timeout 100 nice -n 8 taskset -c 12 \
            "$w/$v-count" "$src" > "$out.alloc"
    done
    if [[ $v != before ]]; then
        python3 -B "$p/observe.py" "$w" "$v" paths graphics > "$w/$v.jsonl"
    fi
done

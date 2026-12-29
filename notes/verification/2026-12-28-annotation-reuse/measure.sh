# From the repository root, pass the Rust implementation commit (see README).
set -euo pipefail
ulimit -s 65536
d=$(realpath notes/verification/2026-12-28-annotation-reuse)
n="$d/../2026-12-28-expression-collection"
base=756b0db42df51f1049fe13dc330f280912a9c6b9
impl=$(git rev-parse "${1:?supply the Rust implementation commit}^{commit}")
W=$(mktemp -d)
echo "Outputs and temporary builds in $W"
export YUMARK_FONTS="$W/fonts" YULANG_CACHE=off CARGO_PROFILE_DEV_DEBUG=0
unset MIMALLOC_ALLOW_THP MIMALLOC_PURGE_DELAY
mkdir "$YUMARK_FONTS" "$W/before" "$W/tree"
for font in latinmodern-math.otf HaranoAjiMincho-Regular.otf HaranoAjiGothic-Medium.otf; do
    ln -s "$(kpsewhich "$font")" "$YUMARK_FONTS/$font"
    test -f "$YUMARK_FONTS/$font"
done
for src in before tree; do
    git archive "$base" | tar -x -C "$W/$src"
done
git diff --binary "$impl^" "$impl" -- crates/yu-core/src > "$W/src.patch"
test -s "$W/src.patch"
git -C "$W/tree" apply --no-index "$W/src.patch"
python3 -B - "$W" <<'PY'
from pathlib import Path
import sys
w = Path(sys.argv[1])
(w / 'single.yu').write_text(''.join(f'my x{i}: int = {i}\n' for i in range(2000)) + 'x1999\n')
(w / 'records.yu').write_text('struct row {id: int, values: list int}\n' + ''.join(
    f'my xs{i}: list row = [row {{id: {i}, values: [1, 2]}}]\n' for i in range(400)) + 'xs399\n')
(w / 'calls.yu').write_text('my inc(x: int) = x+1\n' + ''.join(
    f'my y{i} = inc {i}\n' for i in range(512)) + 'y511\n')
(w / 'unique.yu').write_text(''.join(f'my f{i}(x: int) = x+{i}\n' for i in range(512)) +
    'my once () = [' + ', '.join(f'f{i} {i}' for i in range(512)) + ']\nonce ()\n')
(w / 'nested.yu').write_text('my inc(x: int) = x+1\nmy wrap x = inc x\n' + ''.join(
    f'my y{i} = wrap {i}\n' for i in range(512)) + 'y511\n')
(w / 'nestedrows.yu').write_text('struct row {id: int, values: list int}\n'
    'my keep(xs: list row) = xs\nmy wrap xs = keep xs\n' + ''.join(
    f'my xs{i} = wrap [row {{id: {i}, values: [1, 2]}}]\n' for i in range(400)) + 'xs399\n')
PY

# Reuse the dependencies, rebuilding yu-core in the temporary target for
# each variant. Only the debug build gets the image and hit counters.
export CARGO_TARGET_DIR="$W/out"
for src in before tree; do
    if [[ $src == before ]]; then v=base; else v=scoped; fi
    (
        cd "$W/$src"
        if [[ $src == tree ]]; then
            cargo clean --locked --offline -p yu-core --target-dir "$W/out"
        fi
        args=(--locked --offline -j 4 -p yu-core --features syntax,pdf)
        timeout 1200 cargo build "${args[@]}" --release --example math_pdf
        cp "$CARGO_TARGET_DIR/release/examples/math_pdf" "$W/$src-pdf"
        dir="$CARGO_TARGET_DIR/release/build"
        deps=()
        for folder in "$dir"/*/*/out; do deps+=(-L "dependency=$folder"); done
        for name in yu_core mimalloc; do
            file=$(find "$dir" -name "lib$name-*.rlib" -print -quit)
            test -n "$file"
            deps+=(--extern "$name=$file")
        done
        for f in "$d/../2026-12-27-inference-storage/count.rs" "$d/boundaries.rs" "$n/heads.rs" \
                 "$d"/../{2026-12-28-product-inputs/joins,2026-12-28-propagation/expressions,2026-12-28-expression-walks/signatures}.rs; do
            key=$(basename "$f" .rs)
            rustc --edition 2024 -C opt-level=3 "$f" "${deps[@]}" -o "$W/$v-$key"
            if [[ $key != count ]]; then
                timeout 100 "$W/$v-$key" > "$W/$v-$key.txt"
                cmp "$W/base-$key.txt" "$W/$v-$key.txt"
                tail -1 "$W/$v-$key.txt"
            fi
        done
        timeout 1200 cargo rustc "${args[@]}" --release --lib -- "-Cmetadata=annotations_$src"
        cp "$CARGO_TARGET_DIR/release/libyu_core.rlib" "$W/lib$src.rlib"
        if [[ $src == before ]]; then
            find "$dir/yu-syntax" "$dir/chasa-recover" "$dir/yumark-editor" -name '*.rlib' \
                -exec sha256sum {} + | sort > "$W/dependencies.sha256"
        else
            sha256sum --check "$W/dependencies.sha256"
        fi
        python3 -B "$d/../2026-12-28-private-scalars/image.py"
        if [[ $v == scoped ]]; then python3 -B "$d/hits.py"; fi
        timeout 900 cargo build "${args[@]}" --example math_pdf
        cp "$CARGO_TARGET_DIR/debug/examples/math_pdf" "$W/$src-check"
    )
    (
        cd "$W/before"
        for t in paths graphics single records calls unique nested nestedrows; do
            out="$W/$t-$v"
            file="$W/$t.yu"
            if [[ $t == paths || $t == graphics ]]; then file="examples/yumark_$t/main.yu"; fi
            timeout 60 taskset -c 8 "$W/$v-count" "$file" > "$out.alloc"
            cg=(timeout 120 taskset -c 12 valgrind --tool=callgrind --callgrind-out-file="$out.cg")
            if [[ $t != paths && $t != graphics ]]; then
                "${cg[@]}" "$W/$v-count" "$file" > "$out.cg-alloc" 2> "$out.cg-log"
                cmp "$out.alloc" "$out.cg-alloc"
                continue
            fi
            timeout 60 taskset -c 8 "$W/$src-pdf" --timings --flow "$file" "$out.pdf"
            timeout 60 taskset -c 8 "$W/$src-pdf" --html "$file" "$out.html"
            "${cg[@]}" "$W/$src-pdf" --timings --flow "$file" "$out.cg.pdf" 2> "$out.cg-log"
            YU_IMAGE="$out.image" timeout 90 taskset -c 8 "$W/$src-check" \
                --flow "$file" "$out.check.pdf" 2> "$out.check-log"
            cmp "$out.pdf" "$out.cg.pdf"
            cmp "$out.pdf" "$out.check.pdf"
            for ext in pdf html image; do cmp "$W/$t-base.$ext" "$out.$ext"; done
        done
    )
done

python3 -B "$d/profile.py" "$W" > "$W/profile.jsonl"
deps=()
for folder in "$W/out/release/build"/*/*/out; do deps+=(-L "dependency=$folder"); done
for name in mimalloc libc; do
    file=$(find "$W/out/release/build" -name "lib$name-*.rlib" -print -quit)
    deps+=(--extern "$name=$file")
done
rustc --edition 2024 -C opt-level=3 notes/verification/2026-12-28-expression-collection/combined.rs "${deps[@]}" \
    --extern "before=$W/libbefore.rlib" --extern "stages=$W/libtree.rlib" -o "$W/combined"
ln -s "$W/tree-pdf" "$W/after-pdf"
cd "$W/before"
timeout 180 taskset -c 8 "$W/combined" > "$W/combined.csv"
MIMALLOC_ALLOW_THP=0 timeout 180 taskset -c 8 "$W/combined" > "$W/combined-no-thp.csv"
timeout 360 taskset -c 8 python3 -B "$d/fresh.py" "$W" > "$W/fresh.csv"
for run in 1 2 3 4; do
    MIMALLOC_PURGE_DELAY=-1 timeout 180 taskset -c 8 "$W/combined" > "$W/retain-$run.csv"
done
awk 'NR==1 {print "run," $0} FNR==1 {n++;next} {print n "," $0}' "$W"/retain-{1..4}.csv > "$W/combined-retain.csv"
python3 -B "$d/report.py" "$W"

# Reproduce the single-test stack check on x86-64 Linux. Low limits
# deliberately cause an abort in a child. Do not leave core dumps.
set -euo pipefail
ulimit -c 0
ulimit -s 65536
repo=$PWD
here=$(dirname "$(realpath "$0")")
w=$(mktemp -d)
echo "Workspace $w"
export CARGO_TARGET_DIR="$w/target" CARGO_PROFILE_DEV_DEBUG=0
export YUAMI_CACHE=off YULANG_CACHE=off YUMARK_FONTS="$w/fonts" DEBUGINFOD_URLS=
mkdir "$w/fonts"
for font in latinmodern-math.otf HaranoAjiMincho-Regular.otf HaranoAjiGothic-Medium.otf; do
    ln -s "$(kpsewhich "$font")" "$w/fonts/$font"
    test -s "$w/fonts/$font"
done
ln -s "$(dirname "$(kpsewhich lmroman10-regular.otf)")"/*.otf \
    /usr/share/fonts/truetype/liberation/LiberationSans-*.ttf "$w/fonts/"
target=html::a_composite_caption_is_one_focus_stop_and_a_plain_folio_has_none
for side in before after; do
    src="$w/$side"
    mkdir "$src"
    git -C "$repo" archive f1d672af8d | tar -x -C "$src"
    git -C "$repo" diff --binary 16c8d9e858^ b4c000effe -- crates/yu-core/{src,build,examples/math_pdf} |
        git -C "$src" apply --no-index
    sizes=(2048 2432 2496)
    if [[ $side == after ]]; then
        git -C "$repo" diff --binary 18c700528e^ 18c700528e -- crates/yu-core/src |
            git -C "$src" apply --no-index
        sizes=(1728 1792 2048)
    fi
    (
        cd "$src"
        if [[ $side == after ]]; then cargo clean --offline --locked -p yu-core --profile dev; fi
        timeout 1550 cargo test --locked --offline -j1 -p yu-core --features syntax,pdf \
            --no-run --example math_pdf --message-format=json >"$w/$side.jsonl"
        bin=$(python3 -B - "$w/$side.jsonl" <<'PY'
import json
import sys
[exe] = [o["executable"] for o in map(json.loads, open(sys.argv[1]))
         if o.get("executable") and o["target"]["name"] == "math_pdf"]
print(exe)
PY
        )
        cd crates/yu-core
        args=("$bin" --exact "$target" --nocapture)
        for size in "${sizes[@]}"; do
            out="$w/$side-$size.log"
            if RUST_MIN_STACK=$((size * 1024)) timeout 95 taskset -c 16 "${args[@]}" >"$out" 2>&1; then
                grep '1 passed' "$out"
                echo "$side $size ok"
            else
                grep 'stack overflow' "$out"
                echo "$side $size overflow"
            fi
        done
        unset RUST_MIN_STACK
        if [[ $side == before ]]; then
            timeout 120 taskset -c 16 gdb --nx -q -batch -x "$here/frames.gdb" --args "${args[@]}" >"$w/gdb.log" 2>&1
            python3 -B "$here/frames.py" "$w/gdb.log"
        else
            timeout 95 taskset -c 16 "${args[@]}"
        fi
    )
done

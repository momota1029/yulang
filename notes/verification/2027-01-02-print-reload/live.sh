#!/usr/bin/env bash
# Exercise the integration suites against the exact core used in the release CLI.
set -euo pipefail
d=$(realpath "$1")
cd "$d/new"
dir="$d/build/release"
libs=(-L "dependency=$dir/deps")
for path in "$dir"/build/*/*/out; do libs+=(-L "dependency=$path"); done
for name in yu_core serde_json png; do
    file=$(find "$dir" -name "lib$name-*.rlib" -print -quit)
    test -n "$file"
    libs+=(--extern "$name=$file")
done
export CARGO_MANIFEST_DIR="$PWD/crates/yu-core" RUST_MIN_STACK=67108864 YUMARK_FONTS="$d/fonts"
unset YUAMI_STANDARD_HEADERS
for test in yumark_chapters yumark_session; do
    rustc --edition 2024 --test --cfg 'feature="syntax"' --cfg 'feature="pdf"' "${libs[@]}" \
        "crates/yu-core/tests/$test.rs" -o "$d/$test"
done
cd crates/yu-core
"$d/yumark_chapters" the_article_template_and_math_library_share_one_private_initialization --test-threads=1
"$d/yumark_session" --ignored repeated_math_after_edits changing_ams_math_fonts \
    ams_diagrams_and_run_in_titles a_deferred_figure linked_math_reflows opening_article_gathered_rows \
    --test-threads=1
# The separate slide fixture explicitly requires all Japanese Latin Modern faces.
full=$(mktemp -d)
trap 'rm -r -- "$full"' EXIT
cp "$d/fonts"/*.otf "$full/"
for name in lmsans10-bold lmsans{8,9,10,12,17}-regular lmroman{9,12,17}-regular lmroman12-bold; do
    cp "$(kpsewhich "$name.otf")" "$full/"
done
YUMARK_FONTS="$full" "$d/yumark_session" --ignored ptex_slide_inline_sums --test-threads=1

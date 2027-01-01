set -euo pipefail
before=$(realpath "$1")
after=$(realpath "$2")
work=$(realpath "$3")
export YUMARK_FONTS="$work/fonts" YUAMI_CACHE=off SOURCE_DATE_EPOCH=1800000000
ulimit -s 65536
for file in "$work"/input/math/article.yu notes/verification/yumark-{ams-sections-figures,amsmath-fractions,fences,relations}.yu examples/yumark_article/main.yu; do
    printf '%s\t' "$(basename "$file")"
    for program in "$before" "$after"; do
        tag=$(basename "$program")
        "$program" "$file" -o "$work/$tag-test.pdf" >"$work/$tag.stdout" 2>"$work/$tag.stderr" || { cat "$work/$tag.stderr"; exit 1; }
    done
    for ext in stdout stderr; do cmp "$work/$(basename "$before").$ext" "$work/$(basename "$after").$ext"; done
    cmp "$work/$(basename "$before")-test.pdf" "$work/$(basename "$after")-test.pdf"
    sha256sum "$work/$(basename "$after")-test.pdf"|cut -d' ' -f1
done

#!/usr/bin/env bash
# From the repository root. The comparison directory holds the two binaries and fonts.
set -euo pipefail
work=$(realpath "$1")
here=$(dirname "$0")
export SOURCE_DATE_EPOCH=1800000000 YUAMI_CACHE=off
unset YULANG_CACHE YUMARK_FONTS YUMARK_BODY_FONTS
ulimit -s 65536
bash "$here/../2027-01-01-print-startup/check-math.sh" "$work/base" "$work/compact" "$work"
sed 's/classic=true, font=slide_font(math="sansmath")/classic=false, font=slide_font(math="newtx")/' \
    "$here/slide.yu" > "$work/newtx.yu"
for file in "$here/pieces.yu" "$here/slide.yu" "$work/newtx.yu"; do
    for name in base compact; do
        "$work/$name" "$file" -o "$work/$name.pdf" > "$work/$name.stdout" 2> "$work/$name.stderr" ||
            { cat "$work/$name.stderr" >&2; exit 1; }
    done
    for ext in pdf stdout stderr; do cmp "$work/base.$ext" "$work/compact.$ext"; done
    printf '%s\t' "$(basename "$file")"
    sha256sum "$work/compact.pdf" | cut -d' ' -f1
done
# The parent must reject a second non-label before trying to finish its contents.
cat > "$work/bad-rule.yu" <<'YU'
use std::mark::format::*
use std::mark::typeset::*

my bad = math {mathml:"<mrow class='infer'><mi>P</mi><mfrac></mfrac></mrow>",}
output_as manuscript::get() standard: \part -> part.font.paragraph

...

$$ \bad; $$
YU
for name in base compact; do
    status=0
    YUMARK_FONTS="$work/fonts" "$work/$name" "$work/bad-rule.yu" -o "$work/$name-invalid.pdf" \
        > "$work/$name.stdout" 2> "$work/$name.stderr" || status=$?
    test "$status" = 1 && test ! -e "$work/$name-invalid.pdf" || exit 1
    test ! -s "$work/$name.stdout"
    grep -Fxq 'expected a rule name' "$work/$name.stderr"
done
cmp "$work/base.stderr" "$work/compact.stderr"

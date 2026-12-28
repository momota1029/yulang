# Recreate the measured successive pairs, including the four discarded variants.
set -euo pipefail
v=$(realpath notes/verification)
d="$v/2026-12-29-opposite-columns"
w=$(bash "$v/2026-12-29-prepend-selection/versions.sh" "${1:?new workspace}")
cp -a "$w/ends" "$w/dispatch"
git diff --binary 702db023fe^ 702db023fe -- crates/yu-core/src \
    | git -C "$w/dispatch" apply --no-index
trial() {
    cp -a "$w/$1" "$w/$2"
    git -C "$w/$2" apply --no-index < "$d/$2.patch"
}
trial zero facing
trial facing indexed
trial dispatch chunks
trial dispatch simd
printf '%s\n' "$w"

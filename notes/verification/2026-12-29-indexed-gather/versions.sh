# Pin both sides to the standard library and compiler dependencies used for the comparison.
set -euo pipefail
d=$(realpath notes/verification/2026-12-29-indexed-gather)
mkdir "${1:?new directory}"
w=$(realpath "$1")
mkdir "$w/control"
git archive cddadfaad9 | tar -xf - -C "$w/control"
cp -a "$w/control" "$w/joint"
git diff --binary 6e05dab670 bef9bc9a66 -- crates/yu-core | git -C "$w/joint" apply --no-index
cp -a "$w/joint" "$w/slots"
git diff --binary ded102a842^ ded102a842 -- crates/yu-core | git -C "$w/slots" apply --no-index
cp -a "$w/slots" "$w/four"
git -C "$w/four" apply --no-index < "$d/four.patch"
printf '%s\n' "$w"

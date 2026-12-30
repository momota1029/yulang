# Rebuild the measured pair, including library and test changes in the same series.
set -euo pipefail
mkdir "${1:?new directory}"
w=$(realpath "$1")
mkdir "$w/before"
git archive d5d53ab09e | tar -xf - -C "$w/before"
cp -a "$w/before" "$w/complete"
for rev in 18961ed307 a7593c0525 b82cde8d24 86dee04571 473f03f45a 3b162380d7 3d948f2f07 fec9d68186; do
    git diff --binary "$rev^" "$rev" -- crates lib | git -C "$w/complete" apply --no-index
done
printf '%s\n' "$w"

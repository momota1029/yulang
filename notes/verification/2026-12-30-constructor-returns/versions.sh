# Rebuild the measured pair, including library and test changes in the same series.
set -euo pipefail
mkdir "${1:?new directory}"
w=$(realpath "$1")
mkdir "$w/before"
git archive d5d53ab09e | tar -xf - -C "$w/before"
cp -a "$w/before" "$w/complete"
for rev in bc543a6aaf a93a125630 3d416bb578 c135e70795 a506fb3bed 7f50a4b94e b8bd2f32ee 183f02a2db; do
    git diff --binary "$rev^" "$rev" -- crates lib | git -C "$w/complete" apply --no-index
done
printf '%s\n' "$w"

# Rebuild the measured pair, including library and test changes in the same series.
set -euo pipefail
mkdir "${1:?new directory}"
w=$(realpath "$1")
mkdir "$w/before"
git archive d5d53ab09e | tar -xf - -C "$w/before"
cp -a "$w/before" "$w/complete"
for rev in e0561b7fac c478849367 032cdbf670 f283d2ab9c d543502c74 7152e1c42c 439eef32a4 e9424c8aa5; do
    git diff --binary "$rev^" "$rev" -- crates lib | git -C "$w/complete" apply --no-index
done
printf '%s\n' "$w"

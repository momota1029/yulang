# Use the measured inference revision and the range changes up to the constant map.
set -euo pipefail
mkdir "${1:?new directory}"
w=$(realpath "$1")
mkdir "$w/old"
git archive 2b6e0a0cfd | tar -xf - -C "$w/old"
cp -a "$w/old" "$w/current"
git diff --binary 920daf2b8f^ 1ea4b20d52 -- crates/yu-core lib/std/stats/order.yu | git -C "$w/current" apply --no-index
printf '%s\n' "$w"

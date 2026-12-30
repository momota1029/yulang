# Recreate the two sources used in the paired run.
set -euo pipefail
mkdir "${1:?new directory}"
d=$(realpath "$1")
mkdir "$d/base"
git archive c16cc72c7f | tar -xf - -C "$d/base"
cp -a "$d/base" "$d/take"
git diff --binary 60fc771a14^ 60fc771a14 -- crates/yu-core/src | git -C "$d/take" apply

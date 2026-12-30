# Regenerate the release sources, before the concurrent inference update.
set -euo pipefail
mkdir "${1:?new directory}"
root=$(realpath "$1")
mkdir "$root/before"
git archive 84d3fd19da | tar -xf - -C "$root/before"
cp -a "$root/before" "$root/after"
git diff --binary 8981e7cd97^ 8728452724 -- crates/yu-core/src | git -C "$root/after" apply

# Recreate the sources used for the initial paired run.
set -euo pipefail
mkdir "${1:?new directory}"
d=$(realpath "$1")
mkdir "$d/up"
git archive eb4bbcdc25 | tar -xf - -C "$d/up"
cp -a "$d/up" "$d/after"
git diff --binary be476eb7ab^ be476eb7ab -- \
    Cargo.lock crates/yu-core/{Cargo.toml,src,build} lib | git -C "$d/after" apply -C1
rustfmt --edition 2024 --config skip_children=true \
    "$d/after/crates/yu-core/src/recursive/branch/vm/primitive.rs"

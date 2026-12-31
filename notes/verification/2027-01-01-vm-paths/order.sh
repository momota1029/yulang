#!/usr/bin/env bash
# Use the CLI's own execution profile for each library.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
place=$here/../2027-01-01-vm-placement
d=$(realpath "$1")
v=$2
source=$(realpath "$3")
r=$d/$v
bash "$place/driver.sh" "$r"
features=syntax,pdf
if [[ $v == before || $v == latest ]]; then features+=,jit; fi
export CARGO_TARGET_DIR=$r/target
(cd "$source" && cargo rustc --release --locked -j4 -p yu-core --features "$features" --bin yuami -- \
    -C link-arg=-Xlinker -C "link-arg=--symbol-ordering-file=$r/full.txt" \
    -C link-arg=-Xlinker -C link-arg=--no-warn-symbol-ordering)
cp "$r/target/release/yuami" "$r/yuami-ordered"

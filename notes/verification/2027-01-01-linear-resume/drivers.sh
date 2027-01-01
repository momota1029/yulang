#!/usr/bin/env bash
# Link the runtime counters and uninstrumented timer to the same library.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
root=$(realpath "$1")
v=$2
bin=$root/$v/target/release
src=$here/probe.rs
if [[ $v == normal || $v == latest ]]; then
    src=$root/$v/probe.rs
    sed -e '/#\[cfg(not(after))\]/,+1d' -e '/#\[cfg(after)\]/d' "$here/probe.rs" > "$src"
fi
bash "$here/../2026-12-29-word-counts/link.sh" "$src" "$bin" "$root/$v/probe"
"$root/$v/probe" "$root/cases/"*.yu > "$root/$v/probe.tsv"
bash "$here/../2027-01-01-vm-placement/link.sh" "$root/$v" base both

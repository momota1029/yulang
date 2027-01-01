#!/usr/bin/env bash
# Run in the repository, with the prepared working directory and a revision.
set -euo pipefail
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_DEV_INCREMENTAL=false
unset YUAMI_STANDARD_HEADERS
ulimit -s 65536
here=$(realpath "$(dirname "$0")")
prev=$here/../2027-01-01-vm-paths
root=$(realpath "$1")
work=$(mktemp -d "$root/probe.XXXXXXXX")
trap 'rm -r -- "$work"' EXIT
trap 'exit 1' HUP INT TERM
for group in inputs special coverage; do ln -s "$root/$group" "$work/$group"; done
mkdir "$work/src"
export CARGO_TARGET_DIR="$work/target" CARGO_BUILD_BUILD_DIR="$work/build-dir"
git archive "$2" | tar xf - -C "$work/src"
if [[ $3 == old ]]; then here=$prev; fi
python3 -B "$here/count.py" "$work/src"
(cd "$work/src" && cargo build --locked -j3 -p yu-core --features syntax,pdf,jit --bin yuami)
ln -s "$work/target/debug/yuami" "$work/probe"
python3 -B "$prev/profile.py" "$work" paths cases control repeated special ../coverage

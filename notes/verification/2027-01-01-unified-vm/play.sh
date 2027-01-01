#!/usr/bin/env bash
# From the repository root, with wasm-bindgen, Node and wasm32-unknown-unknown installed.
set -euo pipefail
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
here=$(realpath "$(dirname "$0")")
notes=$here/..
work=$(mktemp -d)
trap 'rm -r -- "$work"' EXIT
trap 'exit 1' HUP INT TERM
bash "$notes/2026-12-31-dense-requests/wasm.sh" "$work/web" "$work/target" >&2
for name in 2026-12-31-short-entry 2026-12-31-portable-dispatch 2026-12-31-first-vm \
            2027-01-01-portable-loop 2027-01-01-vm-entry; do
    bash "$notes/$name/play.sh" "$work/web" >&2
done
bash "$notes/2027-01-01-vm-entry/edge-play.sh" "$work/web" >&2
sha256sum "$work/web"/{,entry.*/,dispatch.*/,ranges.*/,streams.*/,repeated.*/,edges.*/}compare/*.yu |
    cut -d' ' -f1 | sort -u | wc -l

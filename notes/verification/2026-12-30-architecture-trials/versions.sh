#!/usr/bin/env bash
# At repository root, create sources only. No working tree files are patched.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
bash "$here/../2026-12-30-number-and-slot-integration/versions.sh" "${1:?new directory}"
d=$(realpath "$1")
for key in slice counts jit storage; do
    cp -a --reflink=auto "$d/combined" "$d/$key"
    if [[ $key == storage ]]; then
        git -C "$d/$key" apply --no-index "$here/region/storage.patch"
        continue
    fi
    if [[ $key != counts ]]; then
        git -C "$d/$key" apply --no-index "$here/region/experiment.patch"
    fi
    if [[ $key != slice ]]; then
        git -C "$d/$key" apply --no-index "$here/map/experiment.patch"
    fi
done

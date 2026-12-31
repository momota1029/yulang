#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
place=$here/../2027-01-01-vm-placement
d=$(realpath "$1")
for link in base full; do
    variant=compare-$link
    exe=yuami
    if [[ $link == full ]]; then exe=yuami-ordered; fi
    mkdir "$d/$variant"
    ln -s "$d/after/$exe" "$d/$variant/yuami"
    ln -s "$d/normal/$exe" "$d/$variant/yuami-new"
    bash "$place/cli.sh" "$d" "$2/plain-$link-$3" "$3" "$variant" new
done

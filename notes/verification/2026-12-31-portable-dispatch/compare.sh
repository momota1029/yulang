#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
d=$(realpath "$1")
dest=$(realpath "$2")
cpu=$3
mode=$4
mkdir -p "$dest/second"
if [[ $mode == forward ]]; then
    bash "$here/measure.sh" "$d" "$dest" "$cpu" paths first warm cold branches dense daily
elif [[ $mode == reverse ]]; then
    bash "$here/measure.sh" "$d" "$dest/second" "$cpu" daily dense branches cold warm first paths
else
    exit 1
fi

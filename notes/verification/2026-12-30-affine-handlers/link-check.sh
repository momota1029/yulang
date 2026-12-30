#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
here=$(realpath "$(dirname "$0")")
d=$1
label=$2
bin=$3
args=()
if [[ $label != base && $label != before ]]; then args=(--cfg trial); fi
bash "$here/link.sh" "$bin" "$d/bench-$label" "${args[@]}"
"$d/bench-$label" --check "$d/edges/"*.yu "$d/timed/"*.yu >"$d/paths-$label.tsv"
python3 -B "$here/verify.py" "$d" "$label"

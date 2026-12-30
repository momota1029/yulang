#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
d=$(realpath "$1")
bash "$here/../2026-12-30-ssa-native-reuse/inputs.sh" "$d"
cd "$(dirname "$0")"
for name in stop reply product; do
    cp "$name.yu" "$d/compare/"
    python3 -B -c "from rivals import many, $name; print(many($name))" >"$d/compare/$name.out"
done

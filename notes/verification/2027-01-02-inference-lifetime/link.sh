#!/usr/bin/env bash
set -euo pipefail
p=$1
dir=$(cd "$(dirname "$0")" && pwd)
mkdir "$p/meter"
cp "$p/bench/compare.py" "$p/meter/"
python3 -B notes/verification/2027-01-01-inference-reuse/allocation.py "$p"
python3 -B "$dir/workers.py" "$p"
cp "$p/bench/compare.py" "$p/threads/"
for bin in meter alloc threads; do
    python3 -B "$p/$bin/compare.py" --link "$p/build/release" "$p/$bin/test"
done

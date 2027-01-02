#!/usr/bin/env bash
set -euo pipefail
P=$1
T=notes/verification/2027-01-02-inference-retain
dir=$(cd "$(dirname "$0")" && pwd)
mkdir "$P/project"
cp "$P/shadow.focus.events" "$P/project/verify.focus.events"
python3 -B "$T/owners.py" "$P/project"
for n in vertices links reach; do cmp "$T/$n.csv" "$P/project/$n.csv"; done
python3 -B "$dir/roots.py" "$P" "$P/src"

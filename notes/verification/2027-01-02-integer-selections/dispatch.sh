#!/usr/bin/env bash
# Collect instruction addresses and branch simulation independently of perf.
set -euo pipefail
d=$(realpath "$1")
for version in before after; do
    sed -e 's/calls-\$version/dispatch-$version/' \
        -e 's/--tool=callgrind/--tool=callgrind --dump-instr=yes --branch-sim=yes/' \
        notes/verification/2027-01-02-vm-scalar-dispatch/calls.sh | bash -s -- "$d" "$version"
done

#!/usr/bin/env bash
set -euo pipefail
P=$1
name=$2
unset YU_CUT_LOG
export YU_CUT=delta
for order in forward reverse; do
    if [[ $name == after && $order == reverse ]]; then break; fi
    timeout 75 "$P/counter/$name" "$order" >"$P/$name-$order.csv"
    cat "$P/$name-$order.csv"
done

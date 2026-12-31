#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
export PROBE="$here/probe.rs" YUAMI_CACHE=off YULANG_CACHE=off
root=$(realpath "$1")
cpu=$2
mkdir -p "$root/probe"
cd "$root/probe"
printf 'say: 1\n' > tiny.yu
echo 1 > tiny.out
cp ../cases/{init,shared,offset,resume}.{yu,out} .
for kind in mi system; do
    flag=''
    if [[ $kind == system ]]; then flag='--cfg system'; fi
    sed 's|"$here/cold.rs"|"$PROBE" '"$flag"'|' "$here/../2026-12-31-first-traversal/cold-link.sh" >link.sh
    bash link.sh "${3:-$root/target/release}" "$kind"
    /usr/bin/time -o meter.tsv -a -f "$kind\t%e\t%x" taskset -c "$cpu" "./$kind" tiny.yu init.yu shared.yu offset.yu resume.yu > "$kind.csv"
done

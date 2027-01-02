#!/usr/bin/env bash
set -euo pipefail
d=$(realpath "$1")
out="$d/access-$2"
here=$(realpath "$(dirname "$0")")
unset YUAMI_STANDARD_HEADERS
export YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
cd "$d/probe"
timeout 55 taskset -c "${CPU:-8}" "$d/dev/debug/yuami" run --depth 65536 "$here/tiers.yu" >"$out/tiers.out" 2>"$out/tiers.trace" || { tail -8 "$out/tiers.trace";exit 1; }
cat "$out/tiers.out"
wc -l "$out/tiers.trace"

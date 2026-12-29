set -euo pipefail
d=$(cd "$(dirname "$0")" && pwd)
v=$(dirname "$d")
root=${1:?release directory}
dest=${2:?new data directory}
input=${3:?source file}
runs=${4:-120}
mkdir "$dest"
bash "$v/2026-12-29-word-counts/link.sh" "$d/active.rs" "$root" "$dest/active"
mkfifo "$dest/ctl" "$dest/ack"
exec 3<>"$dest/ctl" 4<>"$dest/ack"
ulimit -s 65536
export YUAMI_CACHE=off YULANG_CACHE=off
timeout 330 nice -n12 taskset -c 15 perf record -q -m 128 -e cpu-clock:u -F 2201 -D -1 \
    --control="fifo:$dest/ctl,$dest/ack" -o "$dest/perf.data" -- \
    "$dest/active" "$input" "$runs" "$dest/ctl" "$dest/ack"
perf report --no-children --stdio -i "$dest/perf.data" --sort symbol --percent-limit 0.35 --no-call-graph > "$dest/profile"
sed -En '/^ +[0-9]/{s/yu_core::effect::nominal::syntax::script::cps::(program::)?(machine::)?//g;s/ +$//;p;}' "$dest/profile" | sed -n '1,26p'

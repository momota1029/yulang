#!/usr/bin/env bash
# Run from any directory inside the repository. "run" rebuilds both probes.
set -euo pipefail
dir=$(cd "$(dirname "$0")" && pwd)
cd "$(git -C "$dir" rev-parse --show-toplevel)"
base=3c1d3281fae6a7605ea989bca150a81af231afa4
N=notes/verification
P=$(mktemp -d "${TMPDIR:-/tmp}/yuami-templates.XXXXXXXX")
trap 'rm -r -- "$P"' EXIT
trap 'exit 1' HUP INT TERM
unset PYTHONOPTIMIZE YUAMI_STANDARD_HEADERS YUAMI_TEMPLATE_RUN
export PYTHONDONTWRITEBYTECODE=1 LC_ALL=C.UTF-8
python3 "$dir/verify.py"
python3 "$dir/summary.py" <"$dir/detail.csv" | cmp - "$dir/summary.csv"
rustfmt --edition 2024 --check "$dir/"*.rs
(cd lean && lean --trust=0 -DwarningAsError=true "$dir/Rename.lean")
case ${1:-model} in
    model) paths=(crates/yu-core/src) ;;
    run) paths=() ;;
    *) echo "usage: bash $0 [model|run]" >&2; exit 2 ;;
esac
df -h "$P"
mkdir "$P/clock" "$P/src" "$P/results"
git archive "$base" -- "${paths[@]}" | tar xf - -C "$P/src"
cp -a "$P/src/." "$P/clock/"
python3 "$dir/scopes.py" "$P/clock"
python3 "$dir/trace.py" "$P/src"
if [[ ${1:-model} == model ]]; then
    echo "Models, projections and table checks passed."
    exit 0
fi

export CARGO_TARGET_DIR="$P/build" CARGO_BUILD_JOBS=5 CARGO_PROFILE_DEV_DEBUG=0
export YUAMI_CACHE=off YULANG_CACHE=off YUAMI_WORKLOAD="$P/inputs" RUST_MIN_STACK=33554432
ulimit -s 32768
ulimit -c 0
cd "$P/clock"
python3 "$N/2026-12-31-main-inference/programs.py" "$P/inputs"
source "$N/2027-01-01-inference-cold/paths.sh"
timeout 900 cargo build --locked -j4 -p yu-core --lib --features syntax --release
python3 "$dir/link.py" "$P/build/release" "$P/timed" --timed
cpu=${TEMPLATE_CPU:-10}
taskset -c "$cpu" timeout 115 "$P/timed" "${files[@]}" >"$P/times"
sed '/^CASE 1 /,$d' "$P/times" >"$P/repeat"
for k in 1 2 3; do
    YUAMI_TEMPLATE_RUN=$k taskset -c "$cpu" timeout 115 "$P/timed" "${files[@]}" >>"$P/repeat"
done
out="$P/results"
python3 "$dir/alignment.py" "$P/times" "$P/repeat" >"$out/alignment.csv"
cd "$P/src"
timeout 900 cargo build --locked -j4 -p yu-core --lib --features syntax
python3 "$dir/link.py" "$P/build/debug" "$P/trace"
timeout 60 "$P/trace" "$dir/alias.yu" 2>"$P/alias.trace"
python3 "$dir/verify.py" "$P/alias.trace"
timeout 440 "$P/trace" "${files[@]}" 2>"$P/events"
python3 "$dir/analyze.py" "$P/events" "$P/repeat" "$out"
python3 "$dir/summary.py" <"$out/detail.csv" >"$out/summary.csv"
python3 "$dir/split.py" "$P/events" "$out/families.csv" >"$out/split.csv"
python3 "$dir/infix.py" "$P/events" >"$out/infix.csv"
for name in alignment operations differences split families infix; do
    cmp "$out/$name.csv" "$dir/$name.csv"
done
for name in guard detail; do
    cmp <(cut -d, -f1-6 "$out/$name.csv") <(cut -d, -f1-6 "$dir/$name.csv")
done
cat "$out/summary.csv"

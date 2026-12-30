# Compare both public execution entries with the independent Script VM.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
base=$here/..
mkdir "${1:?new output directory}"
out=$(realpath "$1")
shift
ulimit -c 0
ulimit -s 65536
export YUAMI_CACHE=off YULANG_CACHE=off
tests=(everyday separate-folds boxed-columns short-reductions real-local-state)
for suite in "${tests[@]}"; do
    python3 -B "$base/2026-12-30-$suite/cases.py" "$out/$suite"
done
for build in "$@"; do
    name=${build%%=*}
    dir=$(realpath "${build#*=}")
    for kind in indexed-sums real-local-state; do
        bash "$base/2026-12-29-word-counts/link.sh" "$base/2026-12-30-$kind/check.rs" "$dir" "$out/$name-$kind"
    done
    for suite in "${tests[@]}"; do
        kind=indexed-sums
        if [[ $suite == real-local-state ]]; then kind=$suite; fi
        "$out/$name-$kind" "$out/$suite"/*.yu >"$out/$name-$suite.tsv"
        cut -f1,7 "$out/$name-$suite.tsv" >"$out/$name-$suite.results"
        if [[ -f $out/$suite.expected ]]; then
            cmp "$out/$name-$suite.results" "$out/$suite.expected"
        else
            cp "$out/$name-$suite.results" "$out/$suite.expected"
        fi
        echo "$name $suite $(( $(wc -l < "$out/$suite.expected") - 1 ))"
    done
done

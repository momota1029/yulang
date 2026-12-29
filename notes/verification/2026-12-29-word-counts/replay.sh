# Source from the repository root. Each comparison gets private versions
# and release artifacts. The requested driver supplies clock boundaries.
set -euo pipefail
v=$PWD/notes/verification
base=$v/2026-12-29-word-counts
export YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536

yuami_build_versions() {
    local folder=$1 dest=$2
    shift 2
    w=$(bash "$folder/versions.sh" "$dest")
    ln -s "$w/old" "$w/control"
    bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" "$@"
    bash "$v/2026-12-29-column-scans/build.sh" "$w" "$@"
    mkdir "$w/inputs"
    cd "$w/current"
}

yuami_count_inputs() {
    local lib=$1
    bash "$base/link.sh" "$base/routes.rs" "$w/$lib" "$w/$lib-count"
    "$w/$lib-count" counts "$w/inputs/"*.yu > "$w/$lib-counts.txt"
}

yuami_compare_inputs() {
    local driver=$1 label=$2 old=$3 new=$4 blocks=$5
    local -a extra=()
    shift 5
    if [[ $blocks != default ]]; then extra=("$blocks"); fi
    taskset -c 6-8 python3 -B "$driver" "${extra[@]}" "$w/$old" "$w/$new" "$@" > "$w/$label.csv"
    python3 -B "$driver" "${extra[@]}" "$w/$label.csv"
}

yuami_compare_controls() {
    local label=$1 old=$2 new=$3
    shift 3
    taskset -c 6-8 python3 -B "$base/pairs.py" "$EXAMPLES" "$w/$old" "$w/$new" "$@" > "$w/$label.csv"
    python3 -B "$base/pairs.py" "$w/$label.csv"
}

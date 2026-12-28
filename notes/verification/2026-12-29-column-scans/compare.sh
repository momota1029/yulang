# Run with the tool directory followed by two or more release library directories.
set -euo pipefail
d=$(realpath "${1:?report directory}")
shift
[[ $# -ge 2 ]]
ulimit -s 65536
ulimit -c 0
export YUAMI_CACHE=off YULANG_CACHE=off
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
python3 -B "$d/cases.py" >"$tmp/programs"
for lib in "$@"; do
    deps=()
    for path in "$lib"/build/*/*/out "$lib/deps"; do
        if [[ -d $path ]]; then deps+=(-L "dependency=$path"); fi
    done
    rustc --edition 2024 -O "$d/output.rs" "${deps[@]}" \
        --extern "yu_core=$lib/libyu_core.rlib" -o "$tmp/runner"
    "$tmp/runner" <"$tmp/programs" >"$tmp/new"
    sha256sum "$tmp/new"
    cut -f2 "$tmp/new" | sort | uniq -c
    if [[ -e "$tmp/control" ]]; then
        cmp "$tmp/control" "$tmp/new"
    else
        mv "$tmp/new" "$tmp/control"
    fi
done

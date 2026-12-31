#!/usr/bin/env bash
# Pre-fusion control. Use separate targets to preserve both measured releases.
set -euo pipefail
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
here=$(realpath "$(dirname "$0")")
d=$(realpath "$1")
previous=$d/previous
case "$2" in
    prepare)
        mkdir -p "$previous/src" "$previous/paths" "$previous/plain"
        git archive aed087ae1d | tar xf - -C "$previous/src"
        for f in cases control; do ln -s "$d/$f" "$previous/$f"; done
        ln -s "$d/paths/cases" "$previous/paths/cases"
        bash "$here/../2026-12-31-portable-dispatch/layout.sh" "$previous"
        ;;
    jit|plain)
        features=syntax,pdf,jit
        root=$previous
        if [[ $2 == plain ]]; then features=syntax,pdf; root=$previous/plain; fi
        export CARGO_TARGET_DIR=$root/target
        (
            cd "$previous/src"
            cargo build --release --locked -j4 -p yu-core --lib --features "$features"
        ) >"$root/build.log" 2>&1
        bash "$here/../2026-12-31-first-traversal/cold-link.sh" "$root/target/release" "$root/run-cold-base"
        bash "$here/../2026-12-30-map-and-text/link.sh" "$root/target/release" "$root/run-base"
        ;;
    compare)
        for p in . plain; do
            for f in run-jit run-cold-jit; do ln -s "$d/$p/$f" "$previous/$p/$f"; done
        done
        bash "$here/compare.sh" "$previous" "$3" "$4" forward
        python3 -B "$here/summary.py" "$3" --forward >"$3/summary.tsv"
        ;;
    *) exit 2 ;;
esac

#!/usr/bin/env bash
# Arguments: directory of cases, new output directory, name=release-dir ...
set -euo pipefail
ulimit -s 65536
export LC_ALL=C
here=$(realpath "$(dirname "$0")")
prefix=$(dirname "$here")/2026-12-30
link=notes/verification/2026-12-29-word-counts/link.sh
cases=$1
mkdir "$2"
d=$(realpath "$2")
shift 2
for entry in "$@"; do
    key=${entry%%=*}
    lib=${entry#*=}
    bash "$link" "$prefix-indexed-sums/check.rs" "$lib" "$d/check-$key"
    "$d/check-$key" "$cases/"*.yu >"$d/$key.tsv"
    cut -f1,7 "$d/$key.tsv" | sha256sum | cut -d' ' -f1 | cmp - "$here/answers.sha256"
    bash "$link" "$prefix-everyday-integration/depth.rs" "$lib" "$d/depth-$key"
    "$d/depth-$key" "$cases/"*.yu >"$d/$key-depth.tsv"
    sha256sum "$d/$key-depth.tsv" | cut -d' ' -f1 | cmp - "$here/depth.sha256"
done

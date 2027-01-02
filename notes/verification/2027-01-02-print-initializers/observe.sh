#!/usr/bin/env bash
# Run from the repository root, against a temporary copy of the timed revision.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
d=$(realpath "$1")
mkdir "$d/observe"
git archive 3d294ed9a732e35581af357d061692e21f5c74e1 | tar xf - -C "$d/observe"
python3 -B "$here/observe.py" "$d/observe"
cd "$d/observe"
export GIT_CEILING_DIRECTORIES="$d" CARGO_PROFILE_DEV_DEBUG=0 RUST_MIN_STACK=67108864
unset YUAMI_STANDARD_HEADERS
timeout 720 cargo test --locked -j3 -p yu-core --features syntax,pdf --lib -- \
    observe_standard_writers --nocapture --test-threads=1 >"$d/observe.log" 2>&1
sed 's/^.*\.\.\. verified /verified /' "$d/observe.log" | awk '
    BEGIN {OFS=",";print "writer,variant,globals,atoms,binary,select,other,steps,reads"}
    /^verified / {g=$2; a=$3; b=$4; s=$5; c=$6}
    /^validated / {if (!g || $4!="true") exit 1;steps=$2;q=$3}
    /^standard print / {
        if (!steps || !q || a+b+s+c!=g) exit 1
        print $3,$4,g,a,b,s,c,steps,q;g=steps=q=0;n++
    }
    END {if (n!=6) exit 1}'

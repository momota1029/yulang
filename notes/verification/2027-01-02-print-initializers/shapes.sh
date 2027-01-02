#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
d=$(realpath "$1")
log="$d/shapes.log"
timeout 60 gdb -nx -q -batch -iex 'set auto-load off' -x "$here/shapes.py" \
    --args "$d/headers-before" "$d/shapes.headers" >"$log" 2>&1
grep -q 'exited normally' "$log"
awk 'BEGIN {OFS=",";print "writer,variant,private,all_instructions,two,four,six,other"}
     /^private / {p=$2; code=$3; a=$4; b=$5; c=$6; d=$7}
     /^standard print / {if (!p || a+b+c+d!=p) exit 1;print $3,$4,p,code,a,b,c,d;p=0;n++}
     END {if (n!=6) exit 1}' "$log"

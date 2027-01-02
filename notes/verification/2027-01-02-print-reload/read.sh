#!/usr/bin/env bash
set -euo pipefail
d=$(realpath "$1")
version=$2
headers=standard
if [[ $version != before ]]; then headers=$version;fi
export RUST_MIN_STACK=67108864 PRINT_HEADERS="$d/$headers.headers"
ulimit -s 65536
cd "$d/probe-$version"
timeout 90 "$d/test-$version" >"$d/check-$version.log" 2>&1 || { tail -15 "$d/check-$version.log"; exit 1; }
awk -v version="$version" '
    BEGIN {OFS=","}
    /^columns / {s=$2;sc=$3;e=$4;ec=$5;sw=$6;ew=$7;raw=$8}
    /^buffers / {if ($2!=e) exit 1;r=$3;rc=$4;c=$5;cc=$6;entries=$7;rw=$10;cw=$9}
    /^kinds / {pub=$2;simp=$3;other=$4;nominal=$5;calls=$6;unusual=$7}
    /^prefix / {
        if (pub+e+1!=r || simp+other+nominal+calls+unusual!=e) exit 1
        print version,n+0,raw,s,sc,sw,e,ec,ew,r,rc,rw,c,cc,cw,entries,pub,simp,other,nominal,calls,unusual,$2
        n++
    }
    END {if(n!=6) exit 1}
' "$d/check-$version.log"

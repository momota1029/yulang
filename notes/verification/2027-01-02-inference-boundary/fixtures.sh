#!/usr/bin/env bash
# Use the previous same-name/alias series, followed by inputs outside the domain.
set -euo pipefail
P=$1
N=notes/verification
H=$N/2027-01-02-inference-binders
O=$N/2027-01-02-inference-origins
sed '/^for mode in base /,$d' "$H/check.sh" >"$P/fixtures.sh"
source "$P/fixtures.sh" "$P"
main=("${files[@]}")
sed '/^export YU_ORIGIN/,$d' "$O/clients.sh" | grep -v '^dir=' >"$P/same-name.sh"
source "$P/same-name.sh" "$P"
cat >"$P/clients/fields.yu" <<'YU'
use std::stats::methods::*
my id2 = (\f -> f) (\x -> x)
my a = id2 {x:true,y:1}
my b = id2 {y:40,x:false}
if a.x: b.y + 2 else: 0
YU
cat >"$P/clients/items.yu" <<'YU'
use std::stats::methods::*
my id2 = (\f -> f) (\x -> x)
my copy = id2
my (a,b) = id2 (true,1)
my (c,d) = copy (false,40)
if a: d + 2 else: 0
YU
cat >"$P/clients/cells.yu" <<'YU'
use std::stats::methods::*
my $xs = [7]
my &alias = &xs
my before = $xs
&alias[0] = (1,2)
my q:list any = $xs
(before,q)
YU
cat >"$P/clients/row.yu" <<'YU'
use std::stats::methods::*
my $n = 0
my read = &n.get
&n = 2
say: read()
YU
cat >"$P/clients/product.yu" <<'YU'
use std::stats::methods::*
my keep x y = y
my (p, q) = (keep (0+1), keep (0+2))
if p true: q 41+1 else: 0
YU
cat >"$P/clients/latent.yu" <<'YU'
use std::stats::methods::*
act ask:
    our get: () -> int
my keep x y = ask::get()+y
my (p, _) = (keep ({say "init"; 1}), ())
catch p 3: ask::get(), k -> k 9
catch p 4: ask::get(), k -> k 9
YU
cat >"$P/clients/conflict.yu" <<'YU'
use std::stats::methods::*
my id2 = (\f -> f) (\x -> x)
my a = id2 {x:true,y:1}
my b = id2 {y:false,x:2}
if a.x: b.x + 1 else: 0
YU
edits=("${files[@]}" "$P"/clients/{fields,items,cells,row,product,latent,conflict,shared}.yu)

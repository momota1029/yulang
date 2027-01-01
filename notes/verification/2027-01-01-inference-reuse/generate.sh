set -euo pipefail
M=notes/verification/2026-12-31-main-inference
N=notes/verification/2026-12-31-symbolic-opening
K=notes/verification/2026-12-31-single-list-table
L=notes/verification/2026-12-31-operator-sharing
V=notes/verification/2026-12-31-probe-sharing
W=notes/verification/2026-12-31-syntax-walk
Z=notes/verification/2027-01-01-solve-sharing
P=notes/verification/2027-01-01-expression-sharing
B=notes/verification/2027-01-01-body-constraints
U=notes/verification/2027-01-01-signed-closure
J=notes/verification/2027-01-01-instance-quotient
X=notes/verification/2027-01-01-shared-instance
H=notes/verification/2027-01-01-fused-application
Y=notes/verification/2027-01-01-inference-strategy
tmp="$1"
python3 -B "$V/cases.py" "$tmp"
python3 -B "$M/programs.py" "$tmp/inputs"
python3 -B "$M/differential.py" "$tmp/diffs"
python3 -B "$M/frontiers.py" "$tmp/fronts"
python3 -B "$N/chains.py" "$tmp/scales"
python3 -B "$N/boundaries.py" "$tmp/extra"
python3 -B "$K/list_order.py" "$tmp/order"
python3 -B "$L/operators.py" "$tmp/joint"
python3 -B "$W/inputs.py" "$tmp"
python3 -B "$Z/chains.py" "$tmp/chains"
python3 -B "$P/inputs.py" "$tmp/products"
python3 -B "$B/inputs.py" "$tmp/residual"
python3 -B "$B/layouts.py" "$tmp/layouts"
python3 -B "$U/inputs.py" "$tmp"
python3 -B "$J/heads.py" "$tmp/heads"
python3 -B "$X/inputs.py" "$tmp"
python3 -B "$H/inputs.py" "$tmp"
python3 -B "$P/aliases.py" "$tmp/aliases"
python3 -B "$Y/calls.py" "$tmp/matched"
mkdir "$tmp/shared"
cat > "$tmp/shared/pair.yu" <<'YU'
struct pair {lo: int, hi: int}
my p = pair {lo: 1, hi: 2}
say: ([p], 0, p)
YU
cat > "$tmp/shared/range.yu" <<'YU'
my xs = (0..<131).map: \i -> (i,i+1)
my ys = xs.map: \(x,y) -> (x,(0..<2))
my (a,b) = ys[0]
say: b
YU
mkdir "$tmp/slicing"
cat > "$tmp/slicing/explicit.yu" <<'YU'
my $s = 0
for j in 1..2048:
    my i = std::int::mod j 5
    &s += (std::text::str::index_range "abcdefgh" (i..<(i+3))).len
say $s
YU
cat > "$tmp/slicing/implicit.yu" <<'YU'
my $s = 0
for j in 1..2048:
    my i = std::int::mod j 5
    &s += ("abcdefgh"[i..<(i+3)]).len
say $s
YU

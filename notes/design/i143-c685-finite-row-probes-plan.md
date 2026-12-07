# C685: finite-support row probes versus a single full-effect pole

Write K(R) = (bottom -[output R]-> top) -> B with fixed outer effects.
Antitonicity is exact: K(S) <= K(R) precisely when R is included in S.
Universal tests over all finite-support rows are a possible substitute for
the semantic full row. At any finite depth and rank, inspect the finite
argument domains of the producer Q. If S(rowAll) fails on a domain, pick
one distinguishing probe: only output-row probes depend on the row, and
failure there can be retained by recording one missing occurrence. A finite
union of these occurrences works for all domains before choosing the branch.
Consequently comparisons against every finite row suffice for exactness.

No fixed finite menu of finite rows can do the same: use K of their finite
union, then a fresh occurrence witnesses failure against K(rowAll). An
existential row check is also too weak. These are mathematical witnesses,
not a decidable claim over arbitrary row predicates or a new solver result.

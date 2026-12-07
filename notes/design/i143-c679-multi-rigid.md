# I-143 C679 — multi-rigid captured pair trees

Second cycle for the fixed C678 completeness contract (its first executable
instance was kernel-refuted). Preserve all prior code and counterexamples.
Input is the same resolved AST; the independent C677 typing is unchanged.

A checked leaf refers to a particular `Fin n` rigid source (positive payload
or negative continuation domain); continuation rows/result and the comparison
upper bound must be verified captures. Evaluation indexes a *single* assignment
`Fin n → Ty`; no change to declaration identity or arm bindings. Each leaf
attains its maximum at one assignment. Join of whole-tree observations over
those assignments is equivalent to the componentwise maximum, by the existing
ordered-pair rule, even if two leaves use the same coordinate in opposite
variance. In this fragment two full assignments (all top and all bottom)
already suffice. This is not an assumption of Cartesian independence for live
choices: no atom is pulled through a live disjunction or an inner witness used
by the bound. Unsupported formulas remain as residuals with exact models.

Target theorem: for every binder count, view, valuation and checked left
tree, if the view agrees with the actual environment for each local assignment,
the universal left-tree upper bound holds iff the emitted captured bound holds.
Composition with the residual must preserve all valuations; test actual ASTs
with two declaration-local parameters, not constructed solver outputs.
No new global completeness or principal contract is fixed here.

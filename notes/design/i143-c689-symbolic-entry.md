# C689 design: returned captured-family scheme

Work-only extension to the existing Lean resolved boundary; no changes
to frozen C677 inference, the parser, or the specification. The caller
provides a table of resolved family reference pairs (declaration ID and
external binder index) and an actual Resolved AST. The first fragment is
the existing send skeleton, with independently resolved request and
handler positions. No input contains a candidate, result, valuation or
solver evidence. Other shapes and mixed-center references are outside
this adapter, not rejected in the whole language.

Independent statement: for an arbitrary valuation of the free family
types, interpret the table into semantic unit-payload send signatures
and use the existing inductive Typing on the unchanged resolved AST.
Require evidence that request and handler share their invariant family
identity at the valuation. Across *all* valuations this condition
forces the same binder, not merely ground equality. First prove the
exact minimum theorem for two arbitrary table indices resolving to the
same interpreted signature. Then build a new actually executing outer
entry for captured-family inputs, returning one symbolic scheme before
valuation, with explicit soundness and principal typing theorems. Ground
existing inputs use their existing infer branch unchanged.

Exact scope: one captured-family declaration per request/handler match
and the literal send body. Captured family variable and fresh operation
local binder are not interchangeable. A suspended nonmatch keeps its
original input and is not an assertion of global untypability. Retain
the name-resolved AST, signed latent family identity and pure immediate
row. Ground projection into legacy infer is separate; a numeric key
only denotes a family instance after a valuation has been supplied.
